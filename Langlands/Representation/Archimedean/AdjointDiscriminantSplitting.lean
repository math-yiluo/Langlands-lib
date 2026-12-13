import Langlands.Algebra.RealAdjointDiscriminant
import Langlands.Algebra.ReductiveAdjointRank
import Langlands.BaseChange.CompactCharacterBound.CharpolyFitting
import Langlands.Representation.Archimedean.RealAdjointSliceRegularity

/-! # The real adjoint discriminant in two direct sum decompositions -/

noncomputable section

open LieAlgebra Module Polynomial Langlands.Algebra Langlands.BaseChange.CompactCharacterBound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

attribute [local instance 50] realLieAlgebraNorm realLieAlgebraNormedSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

section Derived

variable [LieAlgebra.IsKilling ℝ (L ⧸ LieAlgebra.center ℝ L)]
local notation "C" => LieAlgebra.center ℝ L
local notation "D" => derivedSeries ℝ L 1

theorem charpoly_ad_derivedPart (x : L) :
    (ad ℝ L x).charpoly = X ^ finrank ℝ C * (ad ℝ D (derivedPart x)).charpoly := by
  have hC (y : L) (hy : y ∈ C) : ad ℝ L x y = 0 := hy x
  have hC' (y : L) (hy : y ∈ C) : ad ℝ L x y ∈ C := by
    rw [hC y hy]
    exact zero_mem _
  have hD (y : L) (_hy : y ∈ D) : ad ℝ L x y ∈ D := by
    rw [ad_eq_comp_derivedPart]
    exact Subtype.property _
  have hc : (ad ℝ L x).restrict (p := (C).toSubmodule) hC' = 0 := by
    exact LinearMap.ext fun y => Subtype.ext (hC y y.2)
  have hd : (ad ℝ L x).restrict (p := (D).toSubmodule) hD = ad ℝ D (derivedPart x) := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change ad ℝ L x (y : L) = _
    rw [ad_eq_comp_derivedPart]
    change ((ad ℝ D (derivedPart x) (derivedPart (y : L))) : L) = _
    rw [derivedPart_coe]
    rfl
  rw [charpoly_eq_mul_restrict isCompl_center_derived_of_isKilling_centerQuotient
    (ad ℝ L x) hC' hD, hc, hd, LinearMap.charpoly_zero]
  rfl

theorem lieRank_eq_center_add_derived :
    LieAlgebra.rank ℝ L = finrank ℝ C + LieAlgebra.rank ℝ D := by
  have ht (x : L) : (ad ℝ L x).charpoly.natTrailingDegree = finrank ℝ C +
      (ad ℝ D (derivedPart x)).charpoly.natTrailingDegree := by
    rw [charpoly_ad_derivedPart, natTrailingDegree_mul (pow_ne_zero _ X_ne_zero)
      (LinearMap.charpoly_monic _).ne_zero, natTrailingDegree_X_pow]
  apply le_antisymm
  · obtain ⟨y, hy⟩ := LieAlgebra.exists_isRegular ℝ D
    have h := rank_le_natTrailingDegree_charpoly_ad ℝ (y : L)
    rwa [ht, derivedPart_coe, (isRegular_iff_natTrailingDegree_charpoly_eq_rank ℝ y).mp hy] at h
  · obtain ⟨x, hx⟩ := LieAlgebra.exists_isRegular ℝ L
    rw [← (isRegular_iff_natTrailingDegree_charpoly_eq_rank ℝ x).mp hx, ht]
    exact Nat.add_le_add_left (rank_le_natTrailingDegree_charpoly_ad ℝ _) _

theorem realAdjointDiscriminant_derivedPart (x : L) :
    realAdjointDiscriminant x = realAdjointDiscriminant (derivedPart (K := ℝ) x) := by
  unfold realAdjointDiscriminant
  rw [charpoly_ad_derivedPart, lieRank_eq_center_add_derived (L := L), Nat.add_comm, coeff_X_pow_mul]

end Derived

section Centralizer

variable {s : L}
local notation "Z" => adjointCentralizer (K := ℝ) s
local notation "P" => LinearMap.range (ad ℝ L s)

theorem charpoly_ad_adjointCentralizer (hs : (ad ℝ L s).IsSemisimple) (y : Z) :
    (ad ℝ L (y : L)).charpoly = (ad ℝ Z y).charpoly *
      (adjointCentralizerTransverseAction s y).charpoly := by
  have hZ (v : L) (hv : v ∈ Z) : ad ℝ L (y : L) v ∈ Z := (Z).lie_mem y.2 hv
  have hP (v : L) (hv : v ∈ P) : ad ℝ L (y : L) v ∈ P :=
    (adjointCentralizerTransverseAction s y ⟨v,hv⟩).2
  exact charpoly_eq_mul_restrict (isCompl_adjointCentralizer_range hs) _ hZ hP

theorem realAdjointDiscriminant_adjointCentralizer (hs : (ad ℝ L s).IsSemisimple) (y : Z) :
    realAdjointDiscriminant (y : L) = realAdjointDiscriminant y * |adjointTransverseDeterminant s y| := by
  have hdiv : X ^ LieAlgebra.rank ℝ Z ∣ (ad ℝ Z y).charpoly :=
    X_pow_dvd_iff.mpr fun _ hn => coeff_eq_zero_of_lt_natTrailingDegree
      (hn.trans_le (rank_le_natTrailingDegree_charpoly_ad ℝ y))
  obtain ⟨q, hq⟩ := hdiv
  unfold realAdjointDiscriminant adjointTransverseDeterminant
  rw [charpoly_ad_adjointCentralizer hs, ← lieRank_adjointCentralizer hs, hq, mul_assoc,
    coeff_X_pow_mul', coeff_X_pow_mul']
  simp only [le_rfl, ite_true, Nat.sub_self]
  rw [← constantCoeff_apply, map_mul, constantCoeff_apply, constantCoeff_apply,
    charpoly_coeff_zero_eq_sign_det, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- The factor left after separating off the centralizer discriminant. -/
def inverseSqrtAdjointTransverseDeterminant (s : L) (y : adjointCentralizer (K := ℝ) s) : ℝ :=
  (Real.sqrt |adjointTransverseDeterminant s y|)⁻¹

theorem inverseSqrtRealAdjointDiscriminant_adjointCentralizer (hs : (ad ℝ L s).IsSemisimple) (y : Z) :
    inverseSqrtRealAdjointDiscriminant (y : L) =
      inverseSqrtAdjointTransverseDeterminant s y * inverseSqrtRealAdjointDiscriminant y := by
  unfold inverseSqrtRealAdjointDiscriminant inverseSqrtAdjointTransverseDeterminant
  rw [realAdjointDiscriminant_adjointCentralizer hs, Real.sqrt_mul (realAdjointDiscriminant_nonneg y),
    mul_inv_rev]

end Centralizer

end Langlands.Archimedean
