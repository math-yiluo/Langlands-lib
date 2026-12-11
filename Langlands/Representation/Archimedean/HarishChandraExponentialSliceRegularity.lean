import Langlands.Analysis.Local.PolynomialZeroSet
import Langlands.Geometry.Manifold.ExponentialConjugationSlice
import Langlands.Representation.Archimedean.HarishChandraAdjointExponential
import Langlands.Representation.Archimedean.HarishChandraExponentialFixedSpace
import Mathlib.Algebra.Lie.Rank
import Mathlib.Topology.Algebra.Module.Equiv.Submodule

/-! # The regular locus of a translated exponential slice -/

open Filter Function LieAlgebra LieSubalgebra MeasureTheory Set
open scoped ContDiff Manifold Topology

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [Group G] [T2Space G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "D" => conjugationDifference I
local notation "Z(" a ")" => realAdjointFixedSubalgebra I a

private abbrev fixedModule (a : G) : Submodule ℝ E := (Z(a)).toSubmodule

local notation "Slice(" a ")" => LinearMap.range (D a) × fixedModule I a

omit [I.Boundaryless] [T2Space G] in
/-- The generalized fixed dimension is constant on conjugacy classes. -/
theorem adjointGeneralizedFixedDimension_conjugation (a k : G) :
    adjointGeneralizedFixedDimension I (k * a * k⁻¹) = adjointGeneralizedFixedDimension I a := by
  let e : E ≃ₗ[ℝ] E := (groupTangentConjugationLieEquiv I k).toLinearEquiv
  let A : Module.End ℝ E := (groupTangentConjugation I a).toLinearMap
  let B : Module.End ℝ E := (groupTangentConjugation I (k * a * k⁻¹)).toLinearMap
  have hB : B = e.conj A := by
    apply LinearMap.ext
    intro x
    change (groupTangentConjugation I (k * a * k⁻¹)) x = _
    rw [groupTangentConjugation_mul, groupTangentConjugation_mul]
    rfl
  have hShift : B - 1 = e.conj (A - 1) := by
    rw [hB, map_sub]
    change e.conj A - 1 = e.conj A - e.conj LinearMap.id
    rw [LinearEquiv.conj_id]
    rfl
  have hzero (T : Module.End ℝ E) :
      T.maxGenEigenspace 1 = (T - 1).maxGenEigenspace 0 := by
    ext
    simp
  change Module.finrank ℝ (B.maxGenEigenspace 1) = Module.finrank ℝ (A.maxGenEigenspace 1)
  rw [hzero B, hzero A, LinearMap.finrank_maxGenEigenspace_zero_eq,
    LinearMap.finrank_maxGenEigenspace_zero_eq, hShift, LinearEquiv.charpoly_conj]

/-- Local exponential conjugation coordinates parametrized by the fixed Lie subalgebra. -/
def fixedExponentialConjugationSlice (a : G) (z : Slice(a)) : G :=
  let k := boundarylessExponential I (z.1 : E)
  k * translatedCentralizerExponential I a z.2 * k⁻¹

theorem isLocalDiffeomorphAt_fixedExponentialConjugationSlice (a : G)
    (ha : IsCompl (LinearMap.range (D a)) (LinearMap.ker (D a))) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Slice(a)) I ∞ (fixedExponentialConjugationSlice I a) 0 := by
  have hker : fixedModule I a = LinearMap.ker (D a) := by
    have h : fixedModule I a = LinearMap.ker (D a⁻¹) := by
      unfold fixedModule realAdjointFixedSubalgebra conjugationDifference
      rw [inv_inv]
      rfl
    rw [h, ker_conjugationDifference_inv]
  let e : Slice(a) ≃L[ℝ] (LinearMap.range (D a) × LinearMap.ker (D a)) :=
    (ContinuousLinearEquiv.refl ℝ _).prodCongr (ContinuousLinearEquiv.ofEq _ _ hker)
  have he := e.toDiffeomorph.isLocalDiffeomorph (0 : Slice(a))
  have h := isLocalDiffeomorphAt_exponentialConjugationSlice I a ha
  have he₀ : e 0 = 0 := map_zero e
  have h' : IsLocalDiffeomorphAt 𝓘(ℝ, LinearMap.range (D a) × LinearMap.ker (D a)) I ∞
      (exponentialConjugationSlice I a) (e 0) := by
    rwa [he₀]
  exact he.comp I G h'

omit [I.Boundaryless] [T2Space G] in
set_option maxHeartbeats 600000 in
private theorem dense_fixedLieRegular (a : G) : Dense {x : Z(a) | IsRegular ℝ x} := by
  let : NormedAddCommGroup Z(a) := inferInstanceAs (NormedAddCommGroup (fixedModule I a))
  let : NormedSpace ℝ Z(a) := inferInstanceAs (NormedSpace ℝ (fixedModule I a))
  let b := Module.finBasis ℝ Z(a)
  let p := (LinearMap.polyCharpoly (ad ℝ Z(a)).toLinearMap b).coeff (LieAlgebra.rank ℝ Z(a))
  have hp : p ≠ 0 := polyCharpoly_coeff_rank_ne_zero ℝ Z(a) b
  have hae : ∀ᵐ v : Fin (Module.finrank ℝ Z(a)) → ℝ, p.eval v ≠ 0 := by
    rw [MeasureTheory.volume_pi]
    exact Analysis.ae_eval_ne_zero volume (Module.finrank ℝ Z(a)) p hp
  have heq : {x : Z(a) | IsRegular ℝ x} = b.equivFun ⁻¹' {v | p.eval v ≠ 0} := by
    ext x
    exact isRegular_iff_coeff_polyCharpoly_rank_ne_zero ℝ b x
  rw [heq]
  exact ((volume : Measure (Fin (Module.finrank ℝ Z(a)) → ℝ)).dense_of_ae hae).preimage
    b.equivFun.toContinuousLinearEquiv.isOpenMap

/-- If the ambient regular locus is dense, regularity on a sufficiently small
    translated exponential slice is equivalent to Lie algebra regularity. -/
theorem eventually_isHarishChandraRegular_translatedCentralizerExponential_iff
    (hDense : Dense {g : G | IsHarishChandraRegular I g}) (a : G)
    (ha : IsCompl (LinearMap.range (D a)) (LinearMap.ker (D a))) :
    ∀ᶠ X : Z(a) in 𝓝 0,
      IsHarishChandraRegular I (translatedCentralizerExponential I a X) ↔ IsRegular ℝ X := by
  let exp := translatedCentralizerExponential I a
  let dim : G → ℕ := adjointGeneralizedFixedDimension I
  have hfixed := eventually_adjointGeneralizedFixedDimension_translatedCentralizerExponential I a ha
  obtain ⟨U, hU, hUopen, hU₀⟩ := mem_nhds_iff.mp hfixed
  obtain ⟨X₀, hX₀reg, hX₀U⟩ :=
    (dense_fixedLieRegular I a).exists_mem_open hUopen ⟨0, hU₀⟩
  have hX₀ : dim (exp X₀) = LieAlgebra.rank ℝ Z(a) :=
    (hU hX₀U).trans ((isRegular_iff_finrank_engel_eq_rank ℝ X₀).mp hX₀reg)
  obtain ⟨φ, hφ₀, hEq⟩ := isLocalDiffeomorphAt_fixedExponentialConjugationSlice I a ha
  let W : Set Slice(a) := φ.source ∩ Prod.snd ⁻¹' U
  have hW : IsOpen W := φ.open_source.inter (hUopen.preimage continuous_snd)
  have hW₀ : (0 : Slice(a)) ∈ W := ⟨hφ₀, hU₀⟩
  have hφW : IsOpen (φ '' W) :=
    φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hW inter_subset_left
  obtain ⟨g, hg, z, hz, rfl⟩ := hDense.exists_mem_open hφW ⟨φ 0, 0, hW₀, rfl⟩
  have hgreg : IsHarishChandraRegular I (φ z) := hg
  let Y : Z(a) := z.2
  have hdimChart : dim (φ z) = Module.finrank ℝ (engel ℝ Y) := by
    rw [← hEq hz.1]
    exact (adjointGeneralizedFixedDimension_conjugation I (exp Y)
      (boundarylessExponential I (z.1 : E))).trans (hU hz.2)
  have hRank : dim (φ z) = LieAlgebra.rank ℝ Z(a) := by
    refine le_antisymm ?_ ?_
    · rw [← hX₀]
      exact hgreg (exp X₀)
    · rw [hdimChart]
      exact rank_le_finrank_engel ℝ Y
  filter_upwards [hfixed] with X hX
  rw [isRegular_iff_finrank_engel_eq_rank, ← hX, ← hRank]
  exact ⟨fun h => le_antisymm (h (φ z)) (hgreg (exp X)), fun h y => h ▸ hgreg y⟩

/-- The regular-locus comparison for a Harish-Chandra class group and a split element. -/
theorem eventually_isHarishChandraRegular_translatedCentralizerExponential_of_harishChandraClass
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (hclass : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure] (a : G)
    (ha : IsCompl (LinearMap.range (D a)) (LinearMap.ker (D a))) :
    ∀ᶠ X : Z(a) in 𝓝 0,
      IsHarishChandraRegular I (translatedCentralizerExponential I a X) ↔ IsRegular ℝ X := by
  have hae : ∀ᵐ g ∂μ, IsHarishChandraRegular I g :=
    ae_iff.mpr (measure_zero_not_isHarishChandraRegular_of_harishChandraClass I hclass μ)
  exact eventually_isHarishChandraRegular_translatedCentralizerExponential_iff I
    (μ.dense_of_ae hae) a ha

end Langlands.Archimedean
