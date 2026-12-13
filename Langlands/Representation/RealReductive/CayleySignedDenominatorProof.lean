import Langlands.Representation.RealReductive.CayleySignedDenominatorStatement
import Langlands.Representation.RealReductive.CayleyDiscriminant
import Langlands.Representation.RealReductive.CayleyQuadraticFactor
import Langlands.Representation.RealReductive.CayleyAxialFactor
import Langlands.Representation.RealReductive.CayleySplitRoot
import Langlands.Representation.RealReductive.CartanCoverExponential

/-! # Signed Weyl denominators across a semiregular Cayley transform -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Langlands.RealReductive

open RealReductiveGroup Filter
open private coe_cartanZeroExp_eq_exp from Langlands.Representation.RealReductive.CartanRootCharacterExponential

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

/-- The two signed denominators share a smooth factor in the quadratic variable. -/
theorem cayleySignedDenominator : CayleySignedDenominatorStatement.{u,v} := by
  intro A _ _ _ _ _ G _ _ _ R hR h hh α hα T U V hT hplane hbr h' V' κ hc hV' hκ hh'
    P hP x hx hother P' hP' x' hs _
  let L := R.cartanZeroToCartan h
  let L' := R.cartanZeroToCartan h'
  let K := ContinuousLinearMap.id ℝ (R.cartanZeroLieAlgebra h) -
    (Complex.imCLM.comp (α.comp L).toContinuousLinearMap).smulRight T
  have hK (Y : R.cartanZeroLieAlgebra h) : α (L (K Y)) = 0 := by
    change α (L (Y - (α (L Y)).im • T)) = 0
    rw [map_sub, map_smul, map_sub, map_smul]
    apply Complex.ext <;> simp [Complex.real_smul, hα.1.2, L, hT]
  let J := (h.toSubmodule.subtype.comp L).toContinuousLinearMap.comp K
  have hJ (Y : R.cartanZeroLieAlgebra h) : ⁅U, J Y⁆ = 0 := by
    change ⁅U, (L (K Y) : R.lieAlgebra)⁆ = 0
    rw [← lie_skew, (hplane.2.2.2.1 _).1, hK]
    simp
  have hU : ⁅U, (L T : R.lieAlgebra)⁆ = V := by
    rw [← lie_skew, (hplane.2.2.2.1 _).1]
    simp [L, hT]
  have hs' : (x'.val.1 : R.zeroGroup) ∈ R.cartanSubgroup h := by rw [hs]; exact x.val.1.property
  obtain ⟨hu, β, hβ, hx', hrate⟩ := exists_cayley_split_root hh hh' hT hplane hbr hc x'.val.1 hs'
  obtain ⟨W, hW, hw⟩ := exists_cayley_discriminant hR hu hU hbr J hJ
  let Z (p : R.cartanZeroLieAlgebra h × ℝ) := K p.1 + p.2 • T
  let Z' (p : R.cartanZeroLieAlgebra h × ℝ) := κ p.1 + p.2 • V'
  have hZ (p : R.cartanZeroLieAlgebra h × ℝ) :
      (L (Z p) : R.lieAlgebra) = J p.1 + p.2 • (L T : R.lieAlgebra) := by
    unfold Z
    rw [map_add, map_smul]
    rfl
  have hZ' (p : R.cartanZeroLieAlgebra h × ℝ) :
      (L' (Z' p) : R.lieAlgebra) = J p.1 + p.2 • V := by
    apply Subtype.ext
    change R.cartanInclusion h' (L' (Z' p)) = R.cartanInclusion h (L (K p.1)) + p.2 • (V : A)
    rw [cartanInclusion_cartanZeroToCartan, cartanInclusion_cartanZeroToCartan]
    change (κ p.1 : A) + p.2 • (V' : A) = (p.1 : A) - (α (L p.1)).im • (T : A) + p.2 • (V : A)
    rw [hκ, hV']
  have hn : α (L T) ≠ 0 := by
    intro he
    exact one_ne_zero (hT.symm.trans (congrArg Complex.im he))
  have hr : R.IsRealCartanRoot h α ↔ false = true := by
    simp only [Bool.false_eq_true, iff_false]
    exact fun hr => one_ne_zero (hT.symm.trans (hr.2 _))
  have h₁ (p : R.cartanZeroLieAlgebra h × ℝ) : α (L (Z p)) = p.2 * α (L T) := by
    unfold Z
    rw [map_add, map_smul, map_add, map_smul, hK, zero_add, Complex.real_smul]
  have h₂ (p : R.cartanZeroLieAlgebra h × ℝ) : β (L' (Z' p)) = p.2 * (1 : ℂ) := by
    rw [mul_one]
    exact hrate _ _ (hK p.1) _ (hZ' p)
  obtain ⟨F, hF, hnF, he⟩ := exists_signed_axial_factor hR hh hP x Z
    (K.continuous.comp continuous_fst |>.add (continuous_snd.smul continuous_const))
    (by simp [Z]) hα.1.1 hx hn h₁ false hr
  obtain ⟨F', hF', _, he'⟩ := exists_signed_axial_factor hR hh' hP' x' Z'
    (κ.continuous_of_finiteDimensional.comp continuous_fst |>.add (continuous_snd.smul continuous_const))
    (by simp [Z']) hβ.1 hx' one_ne_zero h₂ true (iff_of_true hβ rfl)
  simp only [Bool.false_eq_true, ↓reduceIte] at he he'
  have eq₁ (p : R.cartanZeroLieAlgebra h × ℝ) :
      ((p.2 : ℂ) * F p) ^ 2 = (-1 : ℂ) ^ P.card * W (p.1, p.2 ^ 2) := by
    rw [← he p, signedDenominator_sq hh hP, (hw _ _).1, hs]
    change _ * (R.weylDiscriminant (((x.val.1 : R.zeroGroup) : G) * (R.cartanZeroExp h (Z p) : G)) : ℂ) = _
    rw [coe_cartanZeroExp_eq_exp, show (R.cartanZeroToCartan h (Z p) : R.lieAlgebra) = _ from hZ p]
  have eq₂ (p : R.cartanZeroLieAlgebra h × ℝ) :
      ((|p.2| : ℝ) * F' p) ^ 2 = (-1 : ℂ) ^ P'.card * W (p.1, -(p.2 ^ 2)) := by
    rw [← he' p, signedDenominator_sq hh' hP', (hw _ _).2]
    change _ * (R.weylDiscriminant (((x'.val.1 : R.zeroGroup) : G) * (R.cartanZeroExp h' (Z' p) : G)) : ℂ) = _
    rw [coe_cartanZeroExp_eq_exp, show (R.cartanZeroToCartan h' (Z' p) : R.lieAlgebra) = _ from hZ' p]
  obtain ⟨b, D, hb, hD, hcs, hnD, hd⟩ := exists_common_quadratic_factor hW hF hF' (hnF hother)
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) eq₁ eq₂
  refine ⟨b, D, hb, hD, hcs, hnD, ?_⟩
  filter_upwards [hd] with p hp ht
  obtain ⟨hf, hf', hfd, hfd'⟩ := hp ht
  refine ⟨mem_rhoCoverRegularSet_of_signedDenominator_ne_zero hh _ ?_,
    mem_rhoCoverRegularSet_of_signedDenominator_ne_zero hh' _ ?_, ?_, ?_⟩
  · exact (he p).symm ▸ mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) hf
  · exact (he' p).symm ▸ mul_ne_zero (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr ht)) hf'
  · exact (he p).trans (congrArg _ hfd)
  · refine (he' p).trans ?_
    rw [hfd']
    ring

end Langlands.RealReductive
