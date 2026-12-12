import Langlands.BaseChange.CompactCharacterBound.CharpolyFitting
import Langlands.Representation.Archimedean.HarishChandraExponentialSliceEnergy
import Langlands.Representation.Archimedean.HarishChandraExponentialSliceInfinitesimal

noncomputable section

open Function Module NormedSpace Polynomial Set
open scoped ContDiff Manifold

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Geometry.Manifold Langlands.BaseChange.CompactCharacterBound

section Charpoly

variable {F O : Type*} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
  [AddCommGroup O] [Module ℝ O] [FiniteDimensional ℝ O]

private theorem abs_charpoly_coeff_zero (f : Module.End ℝ F) :
    |f.charpoly.coeff 0| = |f.det| := by
  rw [charpoly_coeff_zero_eq_sign_det, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private theorem abs_charpoly_coeff_prodMap_mul_eq
    (A : Module.End ℝ O) (S P : Module.End ℝ F) (hSP : Commute S P)
    (hS : IsCompl (LinearMap.ker S) (LinearMap.range S))
    (hP : ∀ z ∈ LinearMap.ker S, P z = z) :
    |(A.prodMap (P * S)).charpoly.coeff (finrank ℝ (LinearMap.ker S))| =
      |A.det| * |P.det| * |S.charpoly.coeff (finrank ℝ (LinearMap.ker S))| := by
  let k := finrank ℝ (LinearMap.ker S)
  have hPK : ∀ z ∈ LinearMap.ker S, P z ∈ LinearMap.ker S := fun z hz => by
    rw [hP z hz]
    exact hz
  have hPR : ∀ z ∈ LinearMap.range S, P z ∈ LinearMap.range S := by
    simpa only [pow_one] using (mapsTo_ker_range_pow_of_commute hSP 1).2
  have hSK : ∀ z ∈ LinearMap.ker S, S z ∈ LinearMap.ker S := fun z hz => by
    rw [LinearMap.mem_ker.mp hz]
    exact Submodule.zero_mem _
  have hSR : ∀ z ∈ LinearMap.range S, S z ∈ LinearMap.range S :=
    fun z _ => LinearMap.mem_range_self S z
  have hTSK : ∀ z ∈ LinearMap.ker S, (P * S) z ∈ LinearMap.ker S :=
    fun z hz => hPK _ (hSK z hz)
  have hTSR : ∀ z ∈ LinearMap.range S, (P * S) z ∈ LinearMap.range S :=
    fun z hz => hPR _ (hSR z hz)
  have hP₀ : P.restrict hPK = 1 := by
    ext z
    exact hP z z.2
  have hS₀ : S.restrict hSK = 0 := by
    ext z
    exact z.2
  have hT₀ : (P * S).restrict hTSK = 0 := by
    ext z
    rw [LinearMap.coe_restrict_apply, Module.End.mul_apply, LinearMap.mem_ker.mp z.2, map_zero]
    rfl
  have hT₁ : (P * S).restrict hTSR = P.restrict hPR * S.restrict hSR := rfl
  have hdetP : |P.det| = |(P.restrict hPR).det| := by
    rw [← abs_charpoly_coeff_zero P, charpoly_eq_mul_restrict hS P hPK hPR, hP₀,
      ← constantCoeff_apply, map_mul, constantCoeff_apply, constantCoeff_apply, abs_mul,
      abs_charpoly_coeff_zero, abs_charpoly_coeff_zero, map_one, abs_one, one_mul]
  have hs : S.charpoly = X ^ k * (S.restrict hSR).charpoly := by
    rw [charpoly_eq_mul_restrict hS S hSK hSR, hS₀, LinearMap.charpoly_zero]
  have ht : (P * S).charpoly = X ^ k * ((P * S).restrict hTSR).charpoly := by
    rw [charpoly_eq_mul_restrict hS (P * S) hTSK hTSR, hT₀, LinearMap.charpoly_zero]
  change |(A.prodMap (P * S)).charpoly.coeff k| = |A.det| * |P.det| * |S.charpoly.coeff k|
  rw [LinearMap.charpoly_prodMap, ht, mul_left_comm, hs, coeff_X_pow_mul', coeff_X_pow_mul']
  simp only [le_rfl, ite_true, Nat.sub_self]
  rw [← constantCoeff_apply, map_mul,
    constantCoeff_apply, constantCoeff_apply, abs_mul, abs_charpoly_coeff_zero,
    abs_charpoly_coeff_zero, abs_charpoly_coeff_zero, hT₁, map_mul, abs_mul, hdetP, mul_assoc]

end Charpoly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]
  [I.Boundaryless] [T2Space G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
private abbrev fixedLieModule (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => fixedLieModule I a
local notation "Orbit(" a ")" => LinearMap.range (conjugationDifference I a)
local notation "Params(" a ")" => Orbit(a) × Fixed(a)

open private expDifferenceFactor_apply_of_apply_eq_zero from
  Langlands.Representation.Archimedean.HarishChandraExponentialSliceEnergy
open private fixedExponentialSliceDensity_normalization from
  Langlands.Representation.Archimedean.HarishChandraExponentialSliceDensity

/-- The absolute adjoint characteristic coefficient on the fixed Lie algebra. -/
def fixedLieAlgebraDiscriminant (a : G) (k : ℕ) (Y : Fixed(a)) : ℝ :=
  |(LieAlgebra.ad ℝ (realAdjointFixedSubalgebra I a) Y).charpoly.coeff k|

set_option maxHeartbeats 2000000 in
/-- On a translated exponential slice, the absolute group adjoint
    characteristic coefficient is the fixed algebra coefficient times
    the slice density in the block normalization. -/
theorem abs_shiftedAdjointCharpoly_coeff_translatedCentralizerExponential (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) (Y : Fixed(a))
    (hY : let S := LieAlgebra.ad ℝ (realAdjointFixedSubalgebra I a) Y
      IsCompl (LinearMap.ker S) (LinearMap.range S)) :
    let k := finrank ℝ (LinearMap.ker (LieAlgebra.ad ℝ (realAdjointFixedSubalgebra I a) Y))
    |(shiftedAdjointCharpoly I (translatedCentralizerExponential I a Y)).coeff k| =
      fixedExponentialSliceDensity I a (fixedExponentialSliceBlockEquiv I a ha) (0, Y) *
        fixedLieAlgebraDiscriminant I a k Y := by
  intro k
  let T : E →L[ℝ] E := continuousLieAdjoint (G := G) I Y.val
  let S : Module.End ℝ Fixed(a) := LieAlgebra.ad ℝ (realAdjointFixedSubalgebra I a) Y
  let P := (fixedExponentialDerivative I a Y).toLinearMap
  let P₀ := expDifferenceFactor T
  let A := -(exponentialSliceOrbitDerivative I a Y).toLinearMap
  let b := translatedCentralizerExponential I a Y
  let D : E →L[ℝ] E := groupTangentConjugation I b
  let K : E →L[ℝ] E := groupTangentConjugation I a
  have hS (z : Fixed(a)) : (S z).val = T z.val :=
    (continuousLieAdjoint_apply I (Y.val : 𝔤) (z.val : 𝔤)).symm
  have hP (z : Fixed(a)) : (P z).val = P₀ z.val := rfl
  have hSP : Commute S P := by
    ext z
    change (S (P z)).val = (P (S z)).val
    rw [hS, hP, hP, hS]
    exact DFunLike.congr_fun (commute_expDifferenceFactor T).symm.eq z.val
  have hPK (z : Fixed(a)) (hz : z ∈ LinearMap.ker S) : P z = z := by
    apply Subtype.ext
    rw [hP]
    apply expDifferenceFactor_apply_of_apply_eq_zero
    rw [← hS, LinearMap.mem_ker.mp hz]
    rfl
  let q := boundarylessExponential (G := G) I Y.val
  have hq : Commute q a := by
    simpa only [one_smul] using commute_boundarylessExponential_fixed I a Y (1 : ℝ)
  have hba : b = q * a := hq.eq.symm
  have hqAd : (groupTangentConjugation I q : E →L[ℝ] E) = exp T := by
    let Z : 𝔤 := Y.val
    have h := groupTangentConjugation_boundarylessOneParameterSubgroup I Z 1
    rw [one_smul] at h
    exact h
  have hB₀ : D = (groupTangentConjugation I q : E →L[ℝ] E).comp K :=
    (congrArg (fun g : G => (groupTangentConjugation I g : E →L[ℝ] E)) hba).trans
      (groupTangentConjugation_mul I q a)
  have hB : D = (exp T).comp K := hB₀.trans (congrArg (fun R : E →L[ℝ] E => R.comp K) hqAd)
  have hD (z : Fixed(a)) : D z.val - z.val = ((P * S) z).val := by
    have hz : K z.val = z.val := sub_eq_zero.mp z.2
    rw [hB, ContinuousLinearMap.comp_apply, hz]
    rw [Module.End.mul_apply, hP, hS]
    exact DFunLike.congr_fun (exp_sub_one_eq_expDifferenceFactor_mul T) z.val
  have hA (v : Orbit(a)) : D v.val - v.val = (A v).val := by
    change D v.val - v.val = -(v.val - D v.val)
    abel
  let M := (fixedExponentialSliceBlockEquiv I a ha).toLinearEquiv
  have hM : M.conj (A.prodMap (P * S)) = D.toLinearMap - 1 := by
    apply LinearMap.ext
    intro x
    obtain ⟨p, rfl⟩ := M.surjective x
    rw [LinearEquiv.conj_apply_apply, M.symm_apply_apply]
    change (A p.1).val + ((P * S) p.2).val = D (p.1.val + p.2.val) - (p.1.val + p.2.val)
    rw [← hA, ← hD, map_add]
    abel
  change |(D.toLinearMap - 1).charpoly.coeff k| = _
  have hcoeff : |(A.prodMap (P * S)).charpoly.coeff k| =
      |A.det| * |P.det| * |S.charpoly.coeff k| :=
    abs_charpoly_coeff_prodMap_mul_eq A S P hSP hY hPK
  rw [← hM, M.charpoly_conj, hcoeff,
    fixedExponentialSliceDensity_zero_fst I a ha]
  change |A.det| * |P.det| * |S.charpoly.coeff k| =
    |(exponentialSliceOrbitDerivative I a Y).det| * |P.det| * |S.charpoly.coeff k|
  congr 2
  change |(-(exponentialSliceOrbitDerivative I a Y).toLinearMap).det| = _
  rw [← neg_one_smul ℝ (exponentialSliceOrbitDerivative I a Y).toLinearMap, LinearMap.det_smul,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- In another chart normalization the discriminant ratio is scaled by
    the absolute determinant of the change of normalization. -/
theorem abs_shiftedAdjointCharpoly_coeff_translatedCentralizerExponential_normalized
    (a : G) (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a)))
    (L : Params(a) ≃L[ℝ] E) (Y : Fixed(a))
    (hY : let S := LieAlgebra.ad ℝ (realAdjointFixedSubalgebra I a) Y
      IsCompl (LinearMap.ker S) (LinearMap.range S)) :
    let k := finrank ℝ (LinearMap.ker (LieAlgebra.ad ℝ (realAdjointFixedSubalgebra I a) Y))
    let M := fixedExponentialSliceBlockEquiv I a ha
    |(L.symm.toContinuousLinearMap.comp M.toContinuousLinearMap).det| *
        |(shiftedAdjointCharpoly I (translatedCentralizerExponential I a Y)).coeff k| =
      fixedExponentialSliceDensity I a L (0, Y) * fixedLieAlgebraDiscriminant I a k Y := by
  intro k M
  rw [fixedExponentialSliceDensity_normalization I a L M,
    abs_shiftedAdjointCharpoly_coeff_translatedCentralizerExponential I a ha Y hY, mul_assoc]

end Langlands.Archimedean
