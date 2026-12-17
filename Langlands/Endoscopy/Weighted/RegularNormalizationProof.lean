import Langlands.Endoscopy.Weighted.RegularNormalization
import Langlands.Endoscopy.Weighted.OrbitalGermProof
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Normalization of the regular row of Levi transfer -/

open Langlands.LocalField Langlands.CharZeroLocalField Langlands.Endoscopy.SimultaneousTransfer
open ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w t

/-- On the moving lattice, the sum of the initial geometric sums gives an
integral factorization of the scalar matrix `m` through `1 - θ`. -/
theorem movingDeterminant_dvd_pow {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℤ}
    (hθ : θ ^ m = 1) (hdet : (1 - θ).det ≠ 0) : (1 - θ).det ∣ (m : ℤ) ^ n := by
  have hsum : ∑ i ∈ Finset.range m, θ ^ i = 0 := by
    apply (Matrix.isRegular_of_isLeftRegular_det (isRegular_iff_ne_zero.mpr hdet).left).left
    simp only [mul_neg_geom_sum, hθ, sub_self, mul_zero]
  let S := ∑ i ∈ Finset.range m, ∑ k ∈ Finset.range i, θ ^ k
  have hfac : (1 - θ) * S = (m : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    unfold S
    rw [Finset.mul_sum]
    simp only [mul_neg_geom_sum, Finset.sum_sub_distrib, hsum, sub_zero,
      Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  refine ⟨S.det, ?_⟩
  rw [← Matrix.det_mul, hfac, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

/-- The integral determinant divides a power of a unit in the valuation ring. -/
theorem movingDeterminant : MovingDeterminantStatement.{t} := by
  intro F _ _ _ _ _ n m _ hm θ hθ hdet
  have hm' : IsUnit (m : 𝒪[F]) := by
    apply (Valuation.integer.integers (valuation F)).isUnit_iff_valuation_eq_one.mpr
    simpa using valuation_natCast_eq_one F hm
  have hdvd : ((1 - θ).det : 𝒪[F]) ∣ (m : 𝒪[F]) ^ n := by
    simpa using map_dvd (Int.castRingHom 𝒪[F]) (movingDeterminant_dvd_pow hθ hdet)
  have hu := (Valuation.integer.integers (valuation F)).isUnit_iff_valuation_eq_one.mp
    (isUnit_of_dvd_unit hdvd (hm'.pow n))
  refine residueNormalizedAbsoluteValue_unit F (Units.mk0 _ (Int.cast_ne_zero.mpr hdet)) ?_
  rw [Valuation.mem_unitGroup_iff]
  simpa using hu

/-- The full centralizer centralizes the split subgroup, hence lies in the Levi. -/
theorem componentIndex : ComponentIndexStatement.{u,v} := by
  intro A R x M split connected hcomm hsplit hM
  have hle : R.space.centralizer x ≤ M := by
    apply le_trans _ hM
    exact Subgroup.le_centralizer_iff.mpr
      (hsplit.trans (Subgroup.le_centralizer_iff_isMulCommutative.mpr hcomm))
  exact ⟨hle, by rw [inf_eq_right.mpr hle]⟩

/-- Expand the transpose on the original family of representatives, keeping
all contributions to any one orbital index. -/
theorem regularRow : RegularRowStatement.{u,v,w,t} := by
  intro F _ _ _ _ _ n m hm hp θ hθ hdet A B R h T hT j M split hM
    P _ δ connected index Δ J hcomm hsplit hcoeff hJ
  have hrow : T.dualMap (B.eval j.val) = Finsupp.linearCombination ℂ A.eval (h.coeff j) :=
    OrbitalGerm.dualMap_eval hT j
  rw [Ordinary.transferred, LinearMap.comp_apply, hrow, hcoeff,
    movingDeterminant F n m hm hp θ hθ hdet, leviRow, map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finsupp.linearCombination_single, map_smul, hJ, smul_eq_mul, Real.sqrt_one,
    Complex.ofReal_one, one_mul, div_mul_eq_mul_div,
    (componentIndex A R (δ r) M split (connected r) (hcomm r) (hsplit r) hM).2]

/-- Determinant, component index and weighted evaluation in the same normalization. -/
theorem regularNormalization : RegularNormalizationStatement.{u,v,w,t} :=
  ⟨movingDeterminant, componentIndex, regularRow⟩

end Langlands.Endoscopy.Weighted.Unramified
