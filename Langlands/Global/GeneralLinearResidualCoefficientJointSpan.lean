import Langlands.Global.GeneralLinearResidualCoefficientLevelAverage

/-! # A uniform finite-dimensional space for tested cuspidal coefficients -/
noncomputable section
open NumberField MeasureTheory Filter
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
namespace Langlands.Global.GeneralLinearResidual
open Automorphic Automorphic.DiscreteHeckeIsolation Langlands.CompactRepresentativeWeights
open Langlands.Analysis Langlands.FiniteVectors
open CuspidalPairPoles (IsTrivialOnSplitCentre)
attribute [local instance] cuspLeviTensorRationalGroup cuspLeviTensorContinuousGroup
  cuspLeviTensorSmoothGroup cuspLeviTensorStableGroup cuspLeviTensorFormsGroup
  cuspLeviTensorRealizationGroup blockCompactMeasurableSpace blockCompactBorelSpace
  blockCompactSecondCountable levelGroup levelMeasurable levelBorel

variable {F : Type} [Field F] [NumberField F] {r : ℕ}
local notation "n" => (r + 1)
local notation "A" => AdelicGL F n
local notation "K∞" => standardInfiniteCompact F n
variable (L : OpenSubgroup (FiniteAdelicGL F (r + 1))) [CompactSpace L]
local notation "μ" => compactProbabilityHaar L
local notation "ν" => compactProbabilityHaar K∞

omit [CompactSpace L] in
theorem levelCompactPoint_mul (x y : L × K∞) : levelCompactPoint L (x * y) =
    levelCompactPoint L x * levelCompactPoint L y := by
  simp only [levelCompactPoint, Prod.fst_mul, Prod.snd_mul, show (x.1 * y.1).val = x.1.val * y.1.val from rfl,
    Subgroup.coe_mul, map_mul, mul_assoc]
  rw [← mul_assoc (AdelicGL.ofInfinite F n _), AdelicGL.ofInfinite_commute, mul_assoc]

theorem levelCompactAverage_translate (w : C(standardInfiniteCompact F (r + 1), ℂ))
    (f : A → ℂ) (g : A) (x : L × K∞) :
    levelCompactAverage L (leftRegular x.2 w) f g =
      levelCompactAverage L w f (g * levelCompactPoint L x) := by
  unfold levelCompactAverage
  rw [← integral_mul_left_eq_self (fun z : L × K∞ =>
    leftRegular x.2 w z.2 * f (g * levelCompactPoint L z)) x]
  simp only [Prod.snd_mul, leftRegular_apply, inv_mul_cancel_left, levelCompactPoint_mul, mul_assoc]

variable [CompactSpace (AdeleQuotient F)] (S : CuspidalOperatorRealization F r)
local notation "E" => S.realization.coefficientEvaluation F

/-- All joint tests with one fixed level and weight, allowing the translated
coefficient to vary arbitrarily. -/
def projectedCoefficientSpan (w : C(standardInfiniteCompact F (r + 1), ℂ)) : Submodule ℂ (A → ℂ) :=
  Submodule.span ℂ (levelCompactAverage L w '' (translatedCoefficientSpan S : Set (A → ℂ)))

theorem projectedCoefficientSpan_le (hS : IsTrivialOnSplitCentre S)
    (w : C(standardInfiniteCompact F (r + 1), ℂ)) (hw : w ∈ finiteWeights) :
    projectedCoefficientSpan L S w ≤ LinearMap.range E := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨f, hf, rfl⟩
  exact levelCompactAverage_mem L S hS w hw hf

private theorem exists_averageMap (hS : IsTrivialOnSplitCentre S)
    (W : Subrepresentation (leftRegular (K := standardInfiniteCompact F (r + 1))))
    (hW : ∀ u : W.toSubmodule, u.val ∈ finiteWeights)
    {f : A → ℂ} (hf : f ∈ translatedCoefficientSpan S) :
    ∃ T : W.toSubmodule →ₗ[ℂ] S.Space,
      (∀ u, E (T u) = levelCompactAverage L u.val f) ∧
      (∀ (u : W.toSubmodule) (l : L), S.realization.finiteRepresentation l.val (T u) = T u) ∧
      ∀ (k : K∞) u, T (W.toRepresentation k u) = S.realization.compactRepresentation k (T u) := by
  choose a ha using fun u : W.toSubmodule => levelCompactAverage_mem L S hS u.val (hW u) hf
  have hinj := S.realization.coefficientEvaluation_injective F
  have hi (u : W.toSubmodule) := integrable_levelCompactAverage L u.val
    (continuous_of_mem_translatedCoefficientSpan S hf)
  let T : W.toSubmodule →ₗ[ℂ] S.Space :=
    { toFun := a
      map_add' := fun u v => hinj (by
        rw [map_add, ha, ha, ha]
        funext g
        simp only [levelCompactAverage, Submodule.coe_add, ContinuousMap.add_apply, add_mul, Pi.add_apply]
        exact integral_add (hi u g) (hi v g))
      map_smul' := fun c u => hinj (by
        rw [RingHom.id_apply, map_smul, ha, ha]
        funext g
        simp only [levelCompactAverage, Submodule.coe_smul_of_tower, ContinuousMap.smul_apply,
          Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]) }
  have ht (u : W.toSubmodule) : E (T u) = levelCompactAverage L u.val f := ha u
  refine ⟨T, ht, fun u l => hinj ?_, fun k u => hinj ?_⟩
  · funext g
    change E (T u) (g * AdelicGL.ofFinite F n l.val) = E (T u) g
    rw [ht]
    simpa only [levelCompactPoint, Subgroup.coe_one, map_one, mul_one, Module.End.one_apply] using!
      (levelCompactAverage_translate L u.val f g (l, 1)).symm
  · funext g
    change E (T (W.toRepresentation k u)) g = E (T u) (g * AdelicGL.ofInfinite F n k.val)
    rw [ht, ht]
    simpa only [levelCompactPoint, show (1 : L).val = 1 from rfl, map_one, one_mul] using!
      levelCompactAverage_translate L u.val f g (1, k)

/-- Joint admissibility bounds the whole image for a fixed compact test, independently
of the translating element and of the initial vector. -/
theorem finiteDimensional_projectedCoefficientSpan (hS : IsTrivialOnSplitCentre S)
    (w : C(standardInfiniteCompact F (r + 1), ℂ)) (hw : w ∈ finiteWeights) :
    FiniteDimensional ℂ (projectedCoefficientSpan L S w) := by
  let W := orbitSubrepresentation leftRegular w
  have hW : FiniteDimensional ℂ W.toSubmodule := hw
  let e := (Module.finBasis ℂ W.toSubmodule).equivFun
  let σ : Representation ℂ K∞ (Fin (Module.finrank ℂ W.toSubmodule) → ℂ) :=
    { toFun := fun k => e.toLinearMap ∘ₗ W.toRepresentation k ∘ₗ e.symm.toLinearMap
      map_one' := LinearMap.ext fun x => by simp
      map_mul' := fun k₁ k₂ => LinearMap.ext fun x => by simp [Module.End.mul_apply] }
  let J := jointMultiplicitySpace S.realization.finiteRepresentation S.realization.compactRepresentation
    L.toSubgroup σ
  have hJ : FiniteDimensional ℂ J := S.isJointlyAdmissible L _ σ
  let w₀ : W.toSubmodule := ⟨w, self_mem_orbitSpan leftRegular w⟩
  let ev : J →ₗ[ℂ] (A → ℂ) := (E).comp ((LinearMap.applyₗ (e w₀)).comp J.subtype)
  have hr : FiniteDimensional ℂ (LinearMap.range ev) := Module.Finite.range ev
  refine FiniteDimensional.of_injective (Submodule.inclusion (p := projectedCoefficientSpan L S w)
    (p' := LinearMap.range ev) ?_) (Submodule.inclusion_injective _)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨T, hT, hL, hk⟩ := exists_averageMap L S hS W
    (fun u => isFiniteVector_of_mem leftRegular W u.property) hf
  have hmem : T ∘ₗ e.symm.toLinearMap ∈ J := by
    refine (mem_jointMultiplicitySpace _ _ _ σ _).mpr ⟨fun x z => hL _ z, fun k x => ?_⟩
    change T (e.symm (e (W.toRepresentation k (e.symm x)))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact hk k _
  refine ⟨⟨_, hmem⟩, ?_⟩
  change E (T (e.symm (e w₀))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact hT w₀

end Langlands.Global.GeneralLinearResidual
