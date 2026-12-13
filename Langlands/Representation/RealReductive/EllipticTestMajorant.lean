import Langlands.Representation.RealReductive.EllipticXiIntegration
import Langlands.Representation.RealReductive.EllipticHaarComparison
import Langlands.Representation.RealReductive.CartanOrbitalWeightMajorants
import Langlands.Representation.RealReductive.InvariantIntegralConvergence

/-! # The order-zero majorant away from the elliptic Cartan walls -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Set Langlands.QuotientIntegration
open scoped ENNReal NNReal

open private norm_realRootSign from Langlands.Representation.RealReductive.CartanOrbitalWeightMajorants

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {h : LieSubalgebra ℝ R.lieAlgebra} {P : Finset (h →ₗ[ℝ] ℂ)}

local notation "H" => R.cartanSubgroup h

private theorem root_gap_bound [CompactSpace H] (hh : R.IsThetaStableCartan h)
    (hP : R.IsCartanPositiveSystem h P) (t : H) {ε : ℝ} (hε : 0 < ε)
    (hgap : ∀ α ∈ P, ε ≤ ‖(R.cartanRootCharacter h α t : ℂ) - 1‖) :
    ε ^ (2 * P.card) ≤ |R.weylDiscriminant (t : G)| := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, weylDiscriminant_eq_rootProduct hh hP,
    norm_prod, pow_mul, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun α hα => ?_
  let z : ℂˣ := R.cartanRootCharacter h α t
  have hz : ‖(z : ℂ)‖ = 1 := R.norm_cartanRootCharacter_eq_one α t
  have hi : ‖1 - (z : ℂ)⁻¹‖ = ‖(z : ℂ) - 1‖ := by
    rw [← one_mul ‖1 - (z : ℂ)⁻¹‖, ← hz, ← norm_mul, mul_sub, mul_one, mul_inv_cancel₀ z.ne_zero]
  change ε ^ 2 ≤ ‖(1 - (z : ℂ)) * (1 - (z : ℂ)⁻¹)‖
  rw [norm_mul, hi, norm_sub_rev, ← sq]
  exact pow_le_pow_left₀ hε.le (hgap α hα) _

private theorem absorb_length {ε D C a b S X F : ℝ} {n p r : ℕ}
    (hε : 0 < ε) (hD : ε ^ (2 * n) ≤ D) (_hC : 0 < C) (ha : 0 < a) (hb : 0 < b)
    (hS : 0 ≤ S) (hX : 0 ≤ X) (hl : D ^ p * a ≤ C * b)
    (hf : F ≤ S * (X * (b ^ r)⁻¹)) :
    ε ^ (n + 2 * n * p * r) * Real.sqrt D * F ≤
      C ^ r * S * (D * (X * (a ^ r)⁻¹)) := by
  have hd : 0 ≤ D := (pow_nonneg hε.le _).trans hD
  have hs : ε ^ n ≤ Real.sqrt D := by
    rw [Real.le_sqrt (pow_nonneg hε.le _) hd, ← pow_mul, Nat.mul_comm]
    exact hD
  have h1 : ε ^ n * Real.sqrt D ≤ D :=
    (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hd)
  have h2 : ε ^ (2 * n * p) * a ≤ C * b := by
    rw [pow_mul]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hD p) ha.le).trans hl
  have h3 : ε ^ (2 * n * p * r) * (b ^ r)⁻¹ ≤ C ^ r * (a ^ r)⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity),
      pow_mul, ← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h2 _
  calc
    _ ≤ ε ^ (n + 2 * n * p * r) * Real.sqrt D * (S * (X * (b ^ r)⁻¹)) :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ = ε ^ n * Real.sqrt D * (ε ^ (2 * n * p * r) * (b ^ r)⁻¹) * (S * X) := by
      rw [pow_add]; ring
    _ ≤ D * (C ^ r * (a ^ r)⁻¹) * (S * X) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 650000 in
/-- The gap factors pay for the length comparison and the missing half of
the discriminant in the spherical integral. -/
theorem elliptic_test_majorant (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h)
    (hP : R.IsCartanPositiveSystem h P) (d : R.IwasawaCoordinates)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure]
    [μH.IsMulRightInvariant] (ν : Measure (LeftQuotient H)) (hν : IsCompatible H μ μH ν)
    {C : ℝ} (hC : 0 < C) {p : ℕ} (hl : ∀ (g : R.zeroGroup) (t : H),
      |R.weylDiscriminant (t : G)| ^ p * (1 + R.cartanLength (g : G)) ≤
        C * (1 + R.cartanLength ((g : G)⁻¹ * (t : G) * (g : G))))
    (r : ℕ) (f : schwartzSubmodule d) (x : R.rhoCover h P) {ε : ℝ} (hε : 0 < ε)
    (hgap : ∀ α ∈ P, ε ≤ ‖(R.cartanRootCharacter h α x.val.1 : ℂ) - 1‖) :
    ENNReal.ofReal (ε ^ (P.card + 2 * P.card * p * r) * ‖R.invariantIntegral h P ν f.val x‖) ≤
      ((μH univ)⁻¹ * ENNReal.ofReal (C ^ r * schwartzSeminormFamily d
        ([], [], ⟨r, Nat.cast_nonneg _⟩) f)) * ∫⁻ g, R.ellipticXiKernel d r x.val.1 g ∂μ := by
  have hI := connectedRealPointsInnerType A G R hR
  let := R.compactSpace_cartanSubgroup_of_isEllipticCartan hI hh
  let := R.t2Space
  let := R.secondCountableTopology_zeroGroup
  let := R.locallyCompactSpace_zeroGroup
  let t := x.val.1
  let q := P.card + 2 * P.card * p * r
  let S := (schwartzDerivativeSeminorm d [] [] r f.val).toReal
  let D := |R.weylDiscriminant (t : G)|
  have hd : ε ^ (2 * P.card) ≤ D := root_gap_bound hh.1 hP t hε hgap
  have hreg : R.IsRegular (t : G) := abs_pos.mp ((pow_pos hε _).trans_le hd)
  have hc : H ≤ Subgroup.centralizer {(t : R.zeroGroup)} := fun _ hz =>
    Subgroup.mem_centralizer_singleton_iff.mpr (R.commute_of_mem_cartanSubgroup hR hh.1.1 hz t.2).eq
  let F := centralizingOrbitFunction H (t : R.zeroGroup) f.val
  have hF (g : R.zeroGroup) : F (Quotient.mk _ g) = f.val (g⁻¹ * t.val * g) :=
    centralizingOrbitFunction_mk hc _ _
  have hf := mem_schwartzSubmodule_iff.mp f.property
  have hm : Measurable (fun g : R.zeroGroup => ‖F (Quotient.mk _ g)‖ₑ) := by
    simp_rw [hF]
    exact ((continuous_of_isSmoothOnZeroGroup hI hf.1).comp
      ((continuous_id.inv.mul continuous_const).mul continuous_id)).measurable.enorm
  rw [invariantIntegral, norm_mul, norm_mul, norm_realRootSign hR hh.1 t hreg, one_mul,
    norm_weylDenominator_eq_sqrt_abs_discriminant hh.1 hP, ← mul_assoc]
  change ENNReal.ofReal (ε ^ q * Real.sqrt D * ‖∫ z, F z ∂ν‖) ≤
    (μH univ)⁻¹ * ENNReal.ofReal (C ^ r * S) * ∫⁻ g, R.ellipticXiKernel d r t g ∂μ
  rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
  refine (mul_le_mul_right (enorm_integral_le_lintegral_enorm F) _).trans ?_
  rw [lintegral_compact_quotient hν _ hm, mul_left_comm, mul_assoc (μH univ)⁻¹]
  apply mul_le_mul_right
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro g
  have hg := norm_le_of_schwartzSpace hf (Nat.cast_nonneg r) (g⁻¹ * t.val * g)
  rw [Real.rpow_neg (add_nonneg zero_le_one (R.cartanLength_nonneg _)), Real.rpow_natCast] at hg
  dsimp only
  rw [hF, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), ellipticXiKernel,
    ← ENNReal.ofReal_mul (show 0 ≤ C ^ r * S from mul_nonneg (by positivity) ENNReal.toReal_nonneg)]
  apply ENNReal.ofReal_le_ofReal
  exact absorb_length hε hd hC (add_pos_of_pos_of_nonneg one_pos (R.cartanLength_nonneg _))
    (add_pos_of_pos_of_nonneg one_pos (R.cartanLength_nonneg _)) ENNReal.toReal_nonneg
    (sphericalXi_pos d _).le (hl g t) hg

end Langlands.RealReductive.RealReductiveGroup
