import Langlands.Analysis.CompactPolynomialReproducingWeight
import Langlands.Representation.CompactRepresentativeMatrixType
import Langlands.Representation.Archimedean.CompactWeightedOrbit
import Langlands.Representation.RealReductive.Representation

/-! # A single reproducing weight for both sides of a bifinite function -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Langlands.Analysis Langlands.CompactRepresentativeWeights
open scoped InnerProductSpace

namespace Langlands.RealReductive.CompactCompression

section Weight
variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ν : Measure K) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- Riesz representation of evaluation on a finite-dimensional space of finite weights. -/
theorem exists_weight (V : Submodule ℂ C(K, ℂ)) [FiniteDimensional ℂ V]
    (hV : ∀ f ∈ V, IsLeftFinite f) :
    ∃ a : C(K, ℂ), IsLeftFinite a ∧ ∀ f ∈ V, ∫ k, a k * f k ∂ν = f 1 := by
  let L : V →ₗ[ℂ] Lp ℂ 2 ν := (ContinuousMap.toLp 2 ν ℂ).toLinearMap.comp V.subtype
  let W := L.range
  let e := LinearEquiv.ofInjective L ((ContinuousMap.toLp_injective ν).comp Subtype.val_injective)
  let : FiniteDimensional ℂ W := Module.Finite.of_surjective e.toLinearMap e.surjective
  let q : W →L[ℂ] ℂ := (ContinuousMap.evalCLM ℂ (1 : K)).comp
    (V.subtypeL.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  let v : W := (InnerProductSpace.toDual ℂ W).symm q
  have hE : (v : Lp ℂ 2 ν) = ContinuousMap.toLp 2 ν ℂ (e.symm v).val :=
    congrArg Subtype.val (e.apply_symm_apply v).symm
  refine ⟨star (e.symm v).val, (hV _ (e.symm v).property).star, fun f hf => ?_⟩
  calc
    _ = ⟪ContinuousMap.toLp 2 ν ℂ (e.symm v).val, ContinuousMap.toLp 2 ν ℂ f⟫_ℂ := by
      rw [ContinuousMap.inner_toLp]
      simp only [ContinuousMap.star_apply, starRingEnd_apply, mul_comm]
    _ = ⟪v, e ⟨f, hf⟩⟫_ℂ := by rw [← hE]; rfl
    _ = q (e ⟨f, hf⟩) := InnerProductSpace.toDual_symm_apply
    _ = f 1 := by change (e.symm (e ⟨f, hf⟩)).val 1 = _; rw [e.symm_apply_apply]

omit [Group K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
private theorem finite_span (s : Set C(K, ℂ)) (U : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ U]
    (h : ∀ f ∈ s, (f : K → ℂ) ∈ U) : FiniteDimensional ℂ (Submodule.span ℂ s) := by
  let L : C(K, ℂ) →ₗ[ℂ] (K → ℂ) := ContinuousMap.coeFnLinearMap ℂ
  have hl : Submodule.span ℂ s ≤ U.comap L := Submodule.span_le.mpr fun _ hf => h _ hf
  let F := (L.comp (Submodule.span ℂ s).subtype).codRestrict U (fun x => hl x.property)
  refine FiniteDimensional.of_injective F ?_
  intro x y he
  exact Subtype.ext (ContinuousMap.coe_injective (congrArg Subtype.val he))

end Weight

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (K : Subgroup G) [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ν : Measure K) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- The two-sided translate space of a scalar function. -/
def translateSpace (f : G → ℂ) : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ (Set.range fun k : K × K => fun g => f ((k.1 : G) * g * (k.2 : G)))

/-- The same left-finite weight reproduces the function on both sides. -/
theorem exists_bifinite_weight (f : G → ℂ) (hf : Continuous f)
    (hfin : FiniteDimensional ℂ (translateSpace K f)) :
    ∃ a : C(K, ℂ), IsLeftFinite a ∧
      (∀ g, ∫ k, a k * f ((k : G) * g) ∂ν = f g) ∧
      (∀ g, ∫ k, a k * f (g * (k : G)) ∂ν = f g) := by
  let A (g : G) : C(K, ℂ) := ⟨fun k => f ((k : G) * g),
    hf.comp (continuous_subtype_val.mul continuous_const)⟩
  let B (g : G) : C(K, ℂ) := ⟨fun k => f (g * (k : G)),
    hf.comp (continuous_const.mul continuous_subtype_val)⟩
  let U := translateSpace K f
  let left (k : K) : U := ⟨fun g => f ((k : G) * g),
    Submodule.subset_span ⟨(k, 1), by ext; simp⟩⟩
  let right (k : K) : U := ⟨fun g => f (g * (k : G)),
    Submodule.subset_span ⟨(1, k), by ext; simp⟩⟩
  let coeff (t : K → U) : Module.Dual ℂ U →ₗ[ℂ] (K → ℂ) :=
    { toFun := fun l k => l (t k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eval (g : G) := (LinearMap.proj g).comp U.subtype
  let V := Submodule.span ℂ (Set.range A ∪ Set.range B)
  have : FiniteDimensional ℂ V := by
    apply finite_span _ ((coeff left).range ⊔ (coeff right).range)
    rintro _ (⟨g, rfl⟩ | ⟨g, rfl⟩)
    · exact Submodule.mem_sup_left ⟨eval g, rfl⟩
    · exact Submodule.mem_sup_right ⟨eval g, rfl⟩
  have hV : V ≤ finiteWeights.toSubalgebra.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ (⟨g, rfl⟩ | ⟨g, rfl⟩)
    · change IsLeftFinite (A g)
      let res := LinearMap.funLeft ℂ ℂ (fun k : K => (k : G) * g)
      apply finite_span _ (U.map res)
      rintro _ ⟨a, rfl⟩
      refine ⟨(left a⁻¹).val, (left a⁻¹).property, ?_⟩
      funext k
      simp [res, A, left, mul_assoc]
    · change IsLeftFinite (B g)
      apply finite_span _ (coeff right).range
      rintro _ ⟨a, rfl⟩
      refine ⟨eval (g * (a⁻¹ : K)), ?_⟩
      funext k
      simp [coeff, eval, right, B, mul_assoc]
  obtain ⟨a, ha, he⟩ := exists_weight ν V (fun _ hx => hV hx)
  refine ⟨a, ha, fun g => ?_, fun g => ?_⟩
  · simpa [A] using he (A g) (Submodule.subset_span (Or.inl ⟨g, rfl⟩))
  · simpa [B] using he (B g) (Submodule.subset_span (Or.inr ⟨g, rfl⟩))

open Langlands.Archimedean
variable (π : HilbertRepresentation G)

/-- The weighted compact average on the representation space. -/
def average (a : C(K, ℂ)) : π.Space →L[ℂ] π.Space :=
  compactWeightedOrbit ν π.action π.continuous_action ⟨Subtype.val, continuous_subtype_val⟩ a

omit [IsTopologicalGroup G] [ν.IsHaarMeasure] in
theorem average_apply (a : C(K, ℂ)) (x : π.Space) :
    average K ν π a x = ∫ k, a k • π.action (k : G) x ∂ν := rfl

/-- Admissibility makes an average with a left-finite weight finite rank. -/
theorem finite_average (hadm : Archimedean.IsAdmissible π.action K) {a : C(K, ℂ)} (ha : IsLeftFinite a) :
    FiniteDimensional ℂ (average K ν π a).range := by
  obtain ⟨d, σ, F, u, hσ, rfl, hF⟩ := exists_leftRegular_matrixType ha
  exact finiteDimensional_range_compactWeightedOrbit K ν π.action π.continuous_action σ F
    (fun k t v => by rw [hF, leftRegular_apply]) hadm hσ u

/-- A bifinite coefficient agrees with its compression on both sides by a single
finite-rank average. -/
theorem exists_reproducing_average (hadm : Archimedean.IsAdmissible π.action K)
    (x : π.Space) (ℓ : π.Space →L[ℂ] ℂ)
    (hfin : FiniteDimensional ℂ (translateSpace K fun g => ℓ (π.action g x))) :
    ∃ a : C(K, ℂ), IsLeftFinite a ∧ FiniteDimensional ℂ (average K ν π a).range ∧
      ∀ g, ℓ (average K ν π a (π.action g (average K ν π a x))) = ℓ (π.action g x) := by
  have hf : Continuous (fun g => ℓ (π.action g x)) :=
    ℓ.continuous.comp (Continuous.comp π.continuous_action (continuous_id.prodMk continuous_const))
  obtain ⟨a, ha, hl, hr⟩ := exists_bifinite_weight K ν _ hf hfin
  refine ⟨a, ha, finite_average K ν π hadm ha, fun g => ?_⟩
  have he (y : π.Space) (L : π.Space →L[ℂ] ℂ) :
      L (average K ν π a y) = ∫ k, a k * L (π.action (k : G) y) ∂ν := by
    have hint : Integrable (fun k : K => a k • π.action (k : G) y) ν := integrable_compactWeightedOrbit ν π.action π.continuous_action
      ⟨Subtype.val, continuous_subtype_val⟩ a y
    rw [average_apply, ← L.integral_comp_comm hint]
    simp
  rw [he]
  calc
    _ = ∫ k, a k * ℓ (π.action ((k : G) * g) x) ∂ν := by
      apply integral_congr_ae
      filter_upwards with k
      congr 1
      let L := ℓ.comp (π.action ((k : G) * g))
      have hh := he x L
      simp [L] at hh
      rw [hh]
      simpa using hr ((k : G) * g)
    _ = _ := hl g

end Langlands.RealReductive.CompactCompression
