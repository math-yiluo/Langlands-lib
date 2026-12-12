import Langlands.Group.GL.LeviCentralQuotientMeasure
import Langlands.Representation.RealReductive.ConstantTermXiEstimateStatement
import Langlands.Representation.RealReductive.ParabolicXiMoment
import Langlands.Representation.RealReductive.ParabolicXiComparison

/-! # The nilradical estimate for the Schwartz constant term -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal Topology Pointwise

namespace Langlands.RealReductive

open RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

open XiLocalization

namespace ParabolicPair

variable (P : ParabolicPair R) (d : R.IwasawaCoordinates)
local notation "N" => P.nilradicalSubgroup
variable [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
  (μN : Measure P.nilradicalSubgroup) [IsHaarMeasure μN]

omit [IsHaarMeasure μN] in
private theorem integral_of_finite_bound {f : N → ℝ} (hf : Continuous f) (hp : ∀ n, 0 < f n)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (h : ENNReal.ofReal a * (∫⁻ n, ENNReal.ofReal (f n) ∂μN) ≤ ENNReal.ofReal b) :
    Integrable f μN ∧ a * (∫ n, f n ∂μN) ≤ b := by
  have hi : Integrable f μN := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral, Real.enorm_eq_ofReal_abs, abs_of_pos (hp _)]
    apply lt_top_iff_ne_top.mpr
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne'] at h
    exact (not_le_of_gt ENNReal.ofReal_lt_top) h
  refine ⟨hi, (ENNReal.ofReal_le_ofReal_iff hb).mp ?_⟩
  rw [ENNReal.ofReal_mul ha.le, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun n => (hp n).le)]
  exact h

private theorem exists_left_integral :
    ∃ (dM : P.zeroLevi.IwasawaCoordinates) (t C : ℝ), 0 ≤ C ∧
      ∀ (m : P.leviGroup.zeroGroup) (Y : P.splitZeroPart),
        let z := ((m : P.leviSubgroup) : G) * (P.splitPartExp Y : G)
        Integrable (fun n : N => weight d t ((n : G) * z)) μN ∧
        Real.exp (-P.rho Y) * (∫ n : N, weight d t ((n : G) * z) ∂μN) ≤
          C * sphericalXi dM (P.leviZeroGroupEquiv m) := by
  let := R.t2Space
  let : LocallyCompactSpace N := P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let : SecondCountableTopology N := P.nilradicalExpHomeomorph.symm.secondCountableTopology
  let := P.isMulRightInvariant_nilradical μN
  let := Langlands.isInvInvariant_of_isMulRightInvariant μN
  obtain ⟨dM,t,C,-,hC,h⟩ := P.exists_xiFiber_le d μN
  refine ⟨dM,t,C,hC,fun m Y => ?_⟩
  let x := P.leviZeroToSlice m * P.splitZeroExp Y
  have hm : ((m : P.leviSubgroup) : G) ∈ P.zeroLeviSubgroup := ⟨m.val.property,m.property⟩
  have he : P.sliceM x = P.leviZeroGroupEquiv m :=
    Subtype.ext (P.zeroLeviPart_mul_splitPartExp_of_mem hm Y)
  have hr : P.sliceRho x = P.rho Y := congrArg P.rho (P.splitCoord_mul_splitPartExp hm Y)
  have hr' : P.sliceRho x⁻¹ = -P.rho Y := by
    have ho := P.sliceRho_mul 1 1
    have hi := P.sliceRho_mul x x⁻¹
    rw [one_mul] at ho
    rw [mul_inv_cancel] at hi
    linarith
  have bound := h x⁻¹
  rw [xiFiber, hr', map_inv, sphericalXi_inv, he] at bound
  dsimp only
  refine P.integral_of_finite_bound μN ((weight_cont d t).comp (continuous_subtype_val.mul continuous_const))
    (fun _ => weight_pos _ _ _) (Real.exp_pos _) (mul_nonneg hC (sphericalXi_pos dM _).le) ?_
  rw [← lintegral_inv_eq_self (μ := μN) (fun n : N => ENNReal.ofReal (weight d t (((x⁻¹).1 : G) * n)))] at bound
  simp only [Subgroup.coe_inv, ← mul_inv_rev, weight_inv] at bound
  exact bound

end ParabolicPair

private theorem extract_power {x y L b : ℝ} (hx : 0 < x) (hy : 0 < y) (hL : 0 < L)
    (hb : 0 ≤ b) (h : y ≤ L * x) : x ^ (-b) ≤ L ^ b * y ^ (-b) := by
  have t := Real.rpow_le_rpow_of_nonpos hy h (neg_nonpos.mpr hb)
  rw [Real.mul_rpow hL.le hx.le, Real.rpow_neg hL.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hL b)] at t
  exact t

private theorem extract_decay (d : R.IwasawaCoordinates) (x : G) (t : ℝ)
    {p q L b r : ℝ} (hp : 0 < p) (hq : 0 < q) (hL : 0 < L) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hm : p ≤ L * (1 + R.cartanLength x)) (ha : q ≤ L * (1 + R.cartanLength x)) :
    weight d (t + b + r + r) x ≤
      (L ^ b * L ^ r * L ^ r * p ^ (-b) * p ^ (-r) * q ^ (-r)) * weight d t x := by
  have hx := base_pos (R := R) x
  have h := mul_le_mul_of_nonneg_left (extract_power hx hp hL hb hm) (weight_pos d t x).le
  have h' := mul_le_mul h (extract_power hx hp hL hr hm) (Real.rpow_nonneg hx.le _)
    (mul_nonneg (weight_pos d t x).le (by positivity))
  have h'' := mul_le_mul h' (extract_power hx hq hL hr ha) (Real.rpow_nonneg hx.le _)
    (mul_nonneg (mul_nonneg (weight_pos d t x).le (by positivity)) (by positivity))
  unfold weight at *
  simp only [neg_add, Real.rpow_add hx]
  convert h'' using 1 <;> ring

set_option maxHeartbeats 800000 in
/-- The nilradical estimate of Harish-Chandra, §10, Lemma 2. -/
theorem constantTermXiEstimate : ConstantTermXiEstimateStatement.{u,v} := by
  intro A _ _ _ _ _ G _ _ _ R P d dL _ _ μN _ r hr
  obtain ⟨dM,t,C,hC,h⟩ := P.exists_left_integral d μN
  obtain ⟨b,B,hb,hB,hcomp⟩ := P.exists_weight_le_leviXi dM dL
  obtain ⟨L,hL,hsep⟩ := P.length_separate
  let s := t + b + r + r
  let D := L ^ b * L ^ r * L ^ r
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨s,D * C * B,fun m Y => ?_⟩
  let a := (P.splitPartExp Y : G)
  let z := ((m : P.leviSubgroup) : G) * a
  let p := 1 + P.leviGroup.cartanLength m
  let q := 1 + R.cartanLength a
  have hp : 0 < p := base_pos (R := P.leviGroup) m
  have hq : 0 < q := base_pos (R := R) a
  let T := D * p ^ (-b) * p ^ (-r) * q ^ (-r)
  have hT : 0 ≤ T := by unfold T; positivity
  let f (u : ℝ) (n : P.nilradicalSubgroup) := weight d u ((n : G) * z)
  have hf (u : ℝ) (n) : 0 < f u n := weight_pos d u _
  have hle (n) : f s n ≤ T * f t n :=
    extract_decay d _ t hp hq hL hb hr (hsep m Y n).1 (hsep m Y n).2
  obtain ⟨hint,hbase⟩ := h m Y
  have hmaj : Integrable (fun n => T * f t n) μN := hint.const_mul T
  have hs : Integrable (f s) μN := by
    have hc : Continuous (f s) := (weight_cont d s).comp (continuous_subtype_val.mul continuous_const)
    apply hmaj.mono hc.aestronglyMeasurable
    exact ae_of_all _ fun n => by
      rw [Real.norm_of_nonneg (hf s n).le, Real.norm_of_nonneg (mul_nonneg hT (hf t n).le)]
      exact hle n
  simp only [mul_assoc (G := G)]
  refine ⟨hs, ?_⟩
  have hi := integral_mono hs hmaj hle
  rw [integral_const_mul] at hi
  have hc : sphericalXi dM (P.leviZeroGroupEquiv m) * p ^ (-b) ≤ B * sphericalXi dL m := by
    have h' := hcomp m
    rw [weight, P.length_zeroLevi] at h'
    unfold p
    rw [P.length_levi]
    exact h'
  calc
    Real.exp (-P.rho Y) * (∫ n, f s n ∂μN) ≤ Real.exp (-P.rho Y) * (T * ∫ n, f t n ∂μN) :=
      mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le
    _ = T * (Real.exp (-P.rho Y) * ∫ n, f t n ∂μN) := mul_left_comm ..
    _ ≤ T * (C * sphericalXi dM (P.leviZeroGroupEquiv m)) := mul_le_mul_of_nonneg_left hbase hT
    _ = (D * C * p ^ (-r) * q ^ (-r)) * (sphericalXi dM (P.leviZeroGroupEquiv m) * p ^ (-b)) := by
      unfold T
      ring
    _ ≤ (D * C * p ^ (-r) * q ^ (-r)) * (B * sphericalXi dL m) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = D * C * B * sphericalXi dL m * p ^ (-r) * q ^ (-r) := by ring

end Langlands.RealReductive
