/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import TauCeti.Topology.ContinuousMap.ScaleFrom
import TauCeti.MeasureTheory.Measure.ContinuousMap
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.Kernel.Randomization

/-!
# Laws of continuous paths with a given initial law

Let `μ` be a law on the space `C(T, E)` of continuous paths, for example Wiener measure. Adding a
constant `x` to a path of law `μ` gives a path of law `W_x`, and `x ↦ W_x` is a kernel
(`TauCeti.startKernel μ`). For an initial law `r` on `E` the mixture `∫ W_x r(dx)` is
`startKernel μ ∘ₘ r`. It is the law of `ξ + W` for independent `ξ` of law `r` and `W` of law `μ`.

Suppose that `μ`-almost every path is zero at a base time `t₀`. Then under the mixture the initial
value `ω t₀` has law `r` and is independent of the centred path `ω - ω t₀`, which has law `μ`, and
these properties determine the mixture. If moreover `t₀` is the least time and `μ` has independent
increments, then the law of the initial value and the laws of the increments determine it.

## Main definitions and results

* `TauCeti.startKernel`: the kernel `x ↦ W_x`.
* `TauCeti.startKernel_comp_eq_map_prod`, `TauCeti.hasLaw_const_add_startKernel_comp`: the mixture
  is the law of the sum of an initial value of law `r` and an independent path of law `μ`.
* `TauCeti.map_startKernel`, `TauCeti.map_comp_startKernel`, `TauCeti.map_scaleFrom_startKernel`:
  the image of the kernel under measurable maps of path spaces that commute with adding constants,
  such as restriction to a shorter time interval, and scaling about the initial value.
* `TauCeti.hasLaw_eval_startKernel_comp`: the initial value has law `r` under the mixture.
* `TauCeti.map_scaleFrom_zero_startKernel_comp`: scaling by `0` gives constant paths.
* `TauCeti.eq_startKernel_comp_iff`, `TauCeti.eq_startKernel_comp_iff_hasIndepIncrements`: the
  characterisations of the mixture described above, for probability laws `μ` and `r`.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer, 1991,
  §2.5.A.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {T E Ω : Type*} [TopologicalSpace T] [AddCommGroup E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {μ : Measure C(T, E)} {r : Measure E} {t₀ : T}

/-- The kernel which sends `x` to the law of `x + ω`, where the path `ω` has the s-finite law `μ`.
If `μ` is not s-finite, this is the zero kernel. -/
noncomputable def startKernel (μ : Measure C(T, E)) : Kernel E C(T, E) :=
  (Kernel.id ×ₖ Kernel.const E μ).map fun p ↦ .const T p.1 + p.2

/-- The sum of a constant and a path depends measurably on both. -/
private theorem measurable_const_add :
    Measurable fun p : E × C(T, E) ↦ ContinuousMap.const T p.1 + p.2 :=
  ((ContinuousMap.continuous_const'.comp continuous_fst).add continuous_snd).measurable

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- Adding a fixed constant to a path is measurable. -/
private theorem measurable_const_add_left (x : E) :
    Measurable fun ω : C(T, E) ↦ ContinuousMap.const T x + ω :=
  (continuous_const.add continuous_id).measurable

/-- The kernel at `x` is the image of `μ` under adding the constant `x`. -/
@[simp]
theorem startKernel_apply [SFinite μ] (x : E) :
    startKernel μ x = μ.map (.const T x + ·) :=
  Kernel.map_id_prod_const_apply μ _ measurable_const_add x

/-- The kernel is s-finite for every `μ`. -/
instance isSFiniteKernel_startKernel : IsSFiniteKernel (startKernel μ) := by
  unfold startKernel
  infer_instance

/-- The kernel for a finite measure on paths is a finite kernel. -/
instance isFiniteKernel_startKernel [IsFiniteMeasure μ] : IsFiniteKernel (startKernel μ) := by
  unfold startKernel
  infer_instance

/-- The kernel for a probability law on paths is a Markov kernel. -/
instance isMarkovKernel_startKernel [IsProbabilityMeasure μ] :
    IsMarkovKernel (startKernel μ) :=
  Kernel.IsMarkovKernel.map _ measurable_const_add

/-- The mixture over `r` is the image of `r.prod μ` under adding the first component, as a constant
path, to the second. -/
theorem startKernel_comp_eq_map_prod [SFinite μ] :
    startKernel μ ∘ₘ r = (r.prod μ).map fun p ↦ .const T p.1 + p.2 := by
  rw [funext (startKernel_apply (μ := μ))]
  exact (Measure.map_uncurry_prod_eq_bind_map r μ (f := fun x ω ↦ .const T x + ω)
    measurable_const_add.aemeasurable).symm

/-- If a measurable map of path spaces commutes with adding constants, then the image of the kernel
for `μ` is the kernel for the image of `μ`. This applies to restrictions and other changes of time,
and to `ContinuousMap.scaleFrom`. -/
theorem map_startKernel [SFinite μ] {S : Type*} [TopologicalSpace S]
    {G : C(T, E) → C(S, E)} (hG : Measurable G)
    (h : ∀ x ω, G (.const T x + ω) = .const S x + G ω) :
    (startKernel μ).map G = startKernel (μ.map G) := by
  ext1 x
  rw [Kernel.map_apply _ hG, startKernel_apply, startKernel_apply,
    Measure.map_map hG (measurable_const_add_left x),
    Measure.map_map (measurable_const_add_left x) hG]
  exact congrArg μ.map (funext fun ω ↦ h x ω)

/-- Changing time by `φ`, for example restricting paths to a shorter time interval, turns the kernel
for `μ` into the kernel for the image of `μ`. -/
theorem map_comp_startKernel [SFinite μ] {S : Type*} [TopologicalSpace S] (φ : C(S, T)) :
    (startKernel μ).map (fun ω ↦ ω.comp φ) = startKernel (μ.map fun ω ↦ ω.comp φ) :=
  map_startKernel φ.continuous_precomp.measurable fun _ _ ↦ rfl

/-- If `μ`-almost every path is zero at the base time, then scaling paths by `c` about their
initial value turns the kernel for `μ` into the kernel for the image of `μ` under `ω ↦ c • ω`. -/
theorem map_scaleFrom_startKernel [SFinite μ] {R : Type*} [CommRing R] [Module R E]
    [ContinuousConstSMul R E] (h0 : ∀ᵐ ω ∂μ, ω t₀ = 0) (c : R) :
    (startKernel μ).map (ContinuousMap.scaleFrom R t₀ c) = startKernel (μ.map (c • ·)) := by
  rw [map_startKernel (ContinuousMap.scaleFrom R t₀ c).continuous.measurable
    (ContinuousMap.scaleFrom_const_add t₀ c)]
  exact congrArg startKernel (Measure.map_congr
    (h0.mono fun ω hω ↦ ContinuousMap.scaleFrom_of_apply_eq_zero c hω))

/-- Let `P` be a finite measure. If under `P` the random variable `ξ` has law `r`, the random path
`W` has law `μ`, and they are independent, then the path `ξ + W` has the mixture over `r` as its
law. -/
theorem hasLaw_const_add_startKernel_comp [IsFiniteMeasure P] {ξ : Ω → E} {W : Ω → C(T, E)}
    (hξ : HasLaw ξ r P) (hW : HasLaw W μ P) (h : IndepFun ξ W P) :
    HasLaw (fun ω ↦ .const T (ξ ω) + W ω) (startKernel μ ∘ₘ r) P := by
  have : IsFiniteMeasure r := hξ.map_eq ▸ inferInstance
  have : IsFiniteMeasure μ := hW.map_eq ▸ inferInstance
  exact HasLaw.comp ⟨measurable_const_add.aemeasurable, startKernel_comp_eq_map_prod.symm⟩
    (h.hasLaw_prod hξ hW)

/-! ### Paths which are zero at the base time -/

omit [SecondCountableTopology E] in
/-- The initial value and the centred path depend measurably on the path. -/
private theorem measurable_eval_sub :
    Measurable fun ω : C(T, E) ↦ (ω t₀, ω - .const T (ω t₀)) :=
  (ContinuousMap.measurable_eval t₀).prodMk (continuous_id.sub
    (ContinuousMap.continuous_const'.comp (continuous_eval_const t₀))).measurable

/-- If `μ` is a probability law under which the path is almost surely zero at the base time, then
the initial value has law `r` under the mixture over `r`, for every measure `r`. -/
theorem hasLaw_eval_startKernel_comp [IsProbabilityMeasure μ] (h0 : ∀ᵐ ω ∂μ, ω t₀ = 0) :
    HasLaw (fun ω ↦ ω t₀) r (startKernel μ ∘ₘ r) := by
  have hm : Measurable fun ω : C(T, E) ↦ ω t₀ := ContinuousMap.measurable_eval t₀
  refine ⟨hm.aemeasurable, ?_⟩
  have h : (startKernel μ).map (fun ω ↦ ω t₀) = Kernel.id := by
    ext1 x
    rw [Kernel.map_apply _ hm, startKernel_apply, Measure.map_map hm
      (measurable_const_add_left x), Kernel.id_apply]
    have hc : (fun ω : C(T, E) ↦ ω t₀) ∘ (.const T x + ·) =ᵐ[μ] fun _ ↦ x :=
      h0.mono fun ω hω ↦ by simp [hω]
    rw [Measure.map_congr hc, Measure.map_const, measure_univ, one_smul]
  rw [Measure.map_comp _ _ hm, h, Measure.id_comp]

/-- If `μ` is a probability law under which the path is almost surely zero at the base time, then
scaling the mixture over `r` by `0` about the initial value gives the image of `r` under the map
which sends `x` to the constant path `x`. -/
theorem map_scaleFrom_zero_startKernel_comp [IsProbabilityMeasure μ] {R : Type*} [CommRing R]
    [Module R E] [ContinuousConstSMul R E] (h0 : ∀ᵐ ω ∂μ, ω t₀ = 0) :
    (startKernel μ ∘ₘ r).map (ContinuousMap.scaleFrom R t₀ 0) = r.map (.const T) := by
  conv_rhs => rw [← (hasLaw_eval_startKernel_comp (r := r) h0).map_eq, Measure.map_map
    ContinuousMap.continuous_const'.measurable (ContinuousMap.measurable_eval t₀)]
  exact congrArg (Measure.map · _) (funext (ContinuousMap.scaleFrom_zero t₀))

/-- Under the mixture over `r`, the pair of the initial value and the centred path has law
`r.prod μ`, provided that `μ`-almost every path is zero at the base time. -/
theorem map_eval_sub_startKernel_comp [SFinite μ] (h0 : ∀ᵐ ω ∂μ, ω t₀ = 0) :
    (startKernel μ ∘ₘ r).map (fun ω ↦ (ω t₀, ω - .const T (ω t₀))) = r.prod μ := by
  rw [startKernel_comp_eq_map_prod, Measure.map_map measurable_eval_sub measurable_const_add]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h0] with p hp
  ext <;> simp [hp]

/-- If `μ`-almost every path is zero at the base time, then a law `ν` on paths is the mixture over
`r` if and only if the pair of the initial value and the centred path has law `r.prod μ` under
`ν`. -/
theorem eq_startKernel_comp_iff_map_eq [SFinite μ] (h0 : ∀ᵐ ω ∂μ, ω t₀ = 0)
    {ν : Measure C(T, E)} :
    ν = startKernel μ ∘ₘ r ↔ ν.map (fun ω ↦ (ω t₀, ω - .const T (ω t₀))) = r.prod μ := by
  refine ⟨fun h ↦ h ▸ map_eval_sub_startKernel_comp h0, fun h ↦ ?_⟩
  rw [startKernel_comp_eq_map_prod, ← h, Measure.map_map measurable_const_add measurable_eval_sub]
  simp [Function.comp_def]

/-- Let `μ` be a probability law under which the path is almost surely zero at the base time, and
let `r` be a probability law on `E`. A measure `ν` on paths is the mixture over `r` if and only if
under `ν` the initial value has law `r`, the centred path has law `μ`, and the two are
independent. -/
theorem eq_startKernel_comp_iff [IsProbabilityMeasure μ] [IsProbabilityMeasure r]
    (h0 : ∀ᵐ ω ∂μ, ω t₀ = 0) {ν : Measure C(T, E)} :
    ν = startKernel μ ∘ₘ r ↔ HasLaw (fun ω ↦ ω t₀) r ν ∧
      HasLaw (fun ω ↦ ω - .const T (ω t₀)) μ ν ∧
      IndepFun (fun ω ↦ ω t₀) (fun ω ↦ ω - .const T (ω t₀)) ν := by
  rw [eq_startKernel_comp_iff_map_eq h0]
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂, h⟩ ↦
    have := h₁.isProbabilityMeasure
    (h.hasLaw_prod h₁ h₂).map_eq⟩
  have hp : HasLaw (fun ω ↦ (ω t₀, ω - .const T (ω t₀))) (r.prod μ) ν :=
    ⟨measurable_eval_sub.aemeasurable, h⟩
  have := hp.isProbabilityMeasure
  have h₁ : HasLaw (fun ω ↦ ω t₀) r ν := measurePreserving_fst.hasLaw.comp hp
  have h₂ : HasLaw (fun ω ↦ ω - .const T (ω t₀)) μ ν := measurePreserving_snd.hasLaw.comp hp
  exact ⟨h₁, h₂, (indepFun_iff_hasLaw_prodMk_prod h₁ h₂).2 hp⟩

variable [LocallyCompactSpace T] [SecondCountableTopology T] in
/-- Let `μ` be a law under which the path is almost surely zero at the least time and has
independent increments, and let `r` be a probability law on `E`. A measure `ν` on paths is the
mixture over `r` if and only if under `ν` the initial value has law `r` and is independent of the
centred path, the increments are independent, and each increment has the same law as under `μ`. -/
theorem eq_startKernel_comp_iff_hasIndepIncrements [LinearOrder T] [OrderBot T]
    [IsProbabilityMeasure r] (h0 : ∀ᵐ ω ∂μ, ω ⊥ = 0)
    (hμ : HasIndepIncrements (fun t (ω : C(T, E)) ↦ ω t) μ) {ν : Measure C(T, E)} :
    ν = startKernel μ ∘ₘ r ↔ HasLaw (fun ω ↦ ω ⊥) r ν ∧
      IndepFun (fun ω ↦ ω ⊥) (fun ω ↦ ω - .const T (ω ⊥)) ν ∧
      HasIndepIncrements (fun t (ω : C(T, E)) ↦ ω t) ν ∧
      ∀ s t, s ≤ t → HasLaw (fun ω ↦ ω t - ω s) (μ.map fun ω ↦ ω t - ω s) ν := by
  have := hμ.isProbabilityMeasure
  have hsub (s t : T) : Measurable fun ω : C(T, E) ↦ ω t - ω s :=
    (ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval s)
  have hc : Measurable fun ω : C(T, E) ↦ ω - .const T (ω ⊥) :=
    measurable_snd.comp measurable_eval_sub
  rw [eq_startKernel_comp_iff h0]
  refine and_congr_right fun _ ↦ ⟨fun ⟨h, hi⟩ ↦ ⟨hi, ?_, fun s t _ ↦ ⟨(hsub s t).aemeasurable, ?_⟩⟩,
    fun ⟨hi, hν, hl⟩ ↦ ⟨⟨hc.aemeasurable, ?_⟩, hi⟩⟩
  · -- The centred path has the same increments as the path.
    have hd : IdentDistrib (fun ω t ↦ ω t) (fun (ω : C(T, E)) t ↦ (ω - .const T (ω ⊥)) t) μ ν :=
      ⟨ContinuousMap.measurable_coeFun.aemeasurable,
        (ContinuousMap.measurable_coeFun.comp hc).aemeasurable, by
        rw [← h.map_eq, Measure.map_map ContinuousMap.measurable_coeFun hc]; rfl⟩
    simpa [HasIndepIncrements] using hμ.of_identDistrib hd
  · rw [← h.map_eq, Measure.map_map (hsub s t) hc]
    simp [Function.comp_def]
  · refine continuousMap_measure_ext_of_forall_finset_map_restrict_eq fun I ↦ ?_
    rw [Measure.map_map (ContinuousMap.measurable_finsetRestrict I) hc]
    refine (HasIndepIncrements.identDistrib_finset (X := fun t (ω : C(T, E)) ↦ ω t - ω ⊥)
      (Y := fun t (ω : C(T, E)) ↦ ω t) (by simpa [HasIndepIncrements] using hν) hμ (hsub ⊥)
      ContinuousMap.measurable_eval (.of_forall fun ω ↦ sub_self _) h0
      (fun s t hst ↦ ⟨by fun_prop, (hsub s t).aemeasurable, ?_⟩) I).map_eq
    simpa using (hl s t hst).map_eq

end TauCeti
