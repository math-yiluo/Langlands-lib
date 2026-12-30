import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetWeightStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOuterDecay
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeXiIntegrability

/-! # Absorbing adjoint coefficient weights by a change of exponent -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.RealReductive.ParabolicPair
open Langlands.LinearLieGroup _root_.MeasureTheory Set
open private oppositeRayConj oppositeRayConj_add oppositeLogBall isCompact_oppositeLogBall
  exists_oppositeRay_mem_logBall exists_splitCoord_lower_on_oppositeShell from
  Langlands.Representation.RealReductive.LanglandsClassification.OppositeXiIntegrability

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v b

namespace JacquetWeight

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)

private def size (g : G) : ℝ :=
  1 + ‖(R.toUnits g : 𝔸)‖ * ‖(R.toUnits g⁻¹ : 𝔸)‖

private theorem one_le_size (g : G) : 1 ≤ size R g :=
  le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private theorem size_nonneg (g : G) : 0 ≤ size R g :=
  zero_le_one.trans (one_le_size R g)

private theorem continuous_size : Continuous (size R) := by
  have h := Units.continuous_val.comp R.isEmbedding.continuous
  exact continuous_const.add (h.norm.mul (h.comp continuous_inv).norm)

private theorem size_mul (g h : G) : size R (g * h) ≤ size R g * size R h := by
  unfold size
  rw [mul_inv_rev, map_mul, map_mul, Units.val_mul, Units.val_mul]
  calc
    _ ≤ 1 + (‖(R.toUnits g : 𝔸)‖ * ‖(R.toUnits h : 𝔸)‖) *
        (‖(R.toUnits h⁻¹ : 𝔸)‖ * ‖(R.toUnits g⁻¹ : 𝔸)‖) := by
          gcongr <;> exact norm_mul_le _ _
    _ ≤ _ := by
      nlinarith [mul_nonneg (norm_nonneg (R.toUnits g : 𝔸))
          (norm_nonneg (R.toUnits g⁻¹ : 𝔸)),
        mul_nonneg (norm_nonneg (R.toUnits h : 𝔸)) (norm_nonneg (R.toUnits h⁻¹ : 𝔸))]

private theorem polynomial {f : G → ℂ} (hf : f ∈ R.adCoeffAlgebra) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ g, ‖f g‖ ≤ C * size R g ^ d := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨⟨a,b⟩, rfl⟩ := hf
    let L := (traceFormLinearRight b).toContinuousLinearMap
    refine ⟨‖L‖ * ‖a‖, by positivity, 1, fun g => ?_⟩
    change ‖R.adCoeff a b g‖ ≤ _
    rw [pow_one, R.adCoeff_apply, Complex.norm_real, traceForm_comm]
    change ‖L (R.ad g a)‖ ≤ _
    refine (L.le_opNorm _).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [R.ad_apply, ← map_inv]
    calc
      _ ≤ ‖(R.toUnits g : 𝔸)‖ * ‖a‖ * ‖(R.toUnits g⁻¹ : 𝔸)‖ :=
        (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = ‖a‖ * (‖(R.toUnits g : 𝔸)‖ * ‖(R.toUnits g⁻¹ : 𝔸)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
  | algebraMap z =>
    refine ⟨‖z‖, norm_nonneg _, 0, fun g => ?_⟩
    rw [pow_zero, mul_one]
    exact le_rfl
  | add f g _ _ ihf ihg =>
    obtain ⟨C,hC,d,hd⟩ := ihf
    obtain ⟨D,hD,e,he⟩ := ihg
    refine ⟨C + D, add_nonneg hC hD, max d e, fun x => ?_⟩
    rw [Pi.add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((hd x).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (one_le_size R x) (le_max_left d e)) hC))
      ((he x).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (one_le_size R x) (le_max_right d e)) hD)))
  | mul f g _ _ ihf ihg =>
    obtain ⟨C,hC,d,hd⟩ := ihf
    obtain ⟨D,hD,e,he⟩ := ihg
    refine ⟨C * D, mul_nonneg hC hD, d + e, fun x => ?_⟩
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm C]
    exact mul_le_mul (hd x) (he x) (norm_nonneg _) ((norm_nonneg _).trans (hd x))

variable {R} (P : ParabolicPair R)

local notation "N̄" => P.coverNbar (MonoidHom.id G)

private theorem contraction :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ (j : ℕ) (m : N̄),
      size R m ≤ Real.exp (a * j) * size R (oppositeRayConj P j m : G) := by
  let z : G := P.splitPartExp P.regularElement
  let a := size R z⁻¹ * size R z
  have ha : 0 ≤ a := mul_nonneg (size_nonneg R _) (size_nonneg R _)
  have hstep (m : N̄) : size R m ≤ Real.exp a * size R (oppositeRayConj P 1 m : G) := by
    let w : G := oppositeRayConj P 1 m
    have he : z⁻¹ * w * z = (m : G) := by
      change z⁻¹ * ((P.splitPartExp ((1 : ℝ) • P.regularElement) : G) * (m : G) *
        (P.splitPartExp ((1 : ℝ) • P.regularElement) : G)⁻¹) * z = _
      rw [one_smul]
      dsimp [z]
      group
    calc
      size R m = size R (z⁻¹ * w * z) := congrArg _ he.symm
      _ ≤ size R z⁻¹ * size R w * size R z := (size_mul R _ _).trans
        (mul_le_mul_of_nonneg_right (size_mul R _ _) (size_nonneg R _))
      _ = a * size R w := by dsimp [a]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp a)) (size_nonneg R _)
  refine ⟨a, ha, ?_⟩
  intro j m
  induction j with
  | zero =>
    have hzero : (oppositeRayConj P 0 m : G) = m := P.splitFlow_zero P.regularElement m
    simp [hzero]
  | succ j ih =>
    have he : ((j + 1 : ℕ) : ℝ) = 1 + (j : ℝ) := by push_cast; ring
    rw [he, oppositeRayConj_add, mul_add, mul_one, Real.exp_add, mul_comm (Real.exp a), mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (hstep _) (Real.exp_nonneg _))

private theorem exponential :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ r : ℝ, ∀ m : N̄,
      size R m ≤ C * Real.exp (r * P.rho (P.inductionSplitCoord m)) := by
  classical
  obtain ⟨a,ha,hstep⟩ := contraction P
  obtain ⟨δ,hδ,B,hB⟩ := exists_splitCoord_lower_on_oppositeShell P
  let r := 2 * a / δ
  have hr : 0 ≤ r := by positivity
  let H := fun m : N̄ => P.rho (P.inductionSplitCoord m)
  have hH : Continuous H := P.rho.continuous_of_finiteDimensional.comp
    (P.continuous_inductionSplitCoord.comp continuous_subtype_val)
  have hs : Continuous fun m : N̄ => size R m := (continuous_size R).comp continuous_subtype_val
  obtain ⟨C,hC⟩ := (isCompact_oppositeLogBall P).exists_bound_of_continuousOn hs.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_oppositeLogBall P).exists_bound_of_continuousOn
    (hs.mul (Real.continuous_exp.comp (continuous_const.mul hH :
      Continuous fun m => -r * H m))).continuousOn
  let M := |D| + |C| * Real.exp (r * B)
  refine ⟨M, by unfold M; positivity, r, fun m => ?_⟩
  let p := fun j : ℕ => oppositeRayConj P j m ∈ oppositeLogBall P
  have h : ∃ j, p j := exists_oppositeRay_mem_logBall P m
  have hj := Nat.find_spec h
  cases he : Nat.find h with
  | zero =>
    have hz : oppositeRayConj P 0 m = m := Subtype.ext (P.splitFlow_zero P.regularElement m)
    change oppositeRayConj P (Nat.find h) m ∈ _ at hj
    rw [he,Nat.cast_zero,hz] at hj
    have hle : size R m * Real.exp (-r * H m) ≤ M :=
      (Real.le_norm_self _).trans ((hD _ hj).trans ((le_abs_self _).trans
        (le_add_of_nonneg_right (by positivity))))
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv] at hle
    exact (div_le_iff₀ (Real.exp_pos _)).mp hle
  | succ j =>
    have hprev : ¬ p j := Nat.find_min h (by omega)
    change oppositeRayConj P (Nat.find h) m ∈ _ at hj
    rw [he,Nat.cast_succ] at hj
    have hb : δ * (j + 1 : ℝ) / 2 - B ≤ H m := hB j m hj hprev
    have hrate : a * (j + 1 : ℝ) ≤ r * B + r * H m := by
      have heq : r * δ = 2 * a := div_mul_cancel₀ _ hδ.ne'
      calc
        _ = r * (δ * (j + 1 : ℝ) / 2) := by rw [← mul_div_assoc, ← mul_assoc, heq]; ring
        _ ≤ _ := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hr
    have hbound := hstep (j+1) m
    rw [Nat.cast_succ] at hbound
    refine hbound.trans ?_
    calc
      _ ≤ Real.exp (r * B + r * H m) * |C| := mul_le_mul
        (Real.exp_le_exp.mpr hrate) ((Real.le_norm_self _).trans ((hC _ hj).trans
          (le_abs_self _))) (size_nonneg R _) (Real.exp_nonneg _)
      _ = |C| * Real.exp (r * B) * Real.exp (r * H m) := by rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg D))
        (Real.exp_nonneg _)

private theorem bound {f : G → ℂ} (hf : f ∈ R.adCoeffAlgebra) (w : G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ r : ℝ, ∀ m : N̄,
      ‖f (w * m)‖ ≤ C * Real.exp (r * P.rho (P.inductionSplitCoord m)) := by
  have ht := R.translate_mem_adCoeffAlgebra w⁻¹ hf
  simp only [inv_inv] at ht
  obtain ⟨D,hD,d,hd⟩ := polynomial R ht
  obtain ⟨C,hC,r,hr⟩ := exponential P
  refine ⟨D * C ^ d, by positivity, d * r, fun m => (hd m).trans ?_⟩
  rw [mul_assoc (d : ℝ), Real.exp_nat_mul, mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (size_nonneg R _) (hr m) d) hD

end JacquetWeight

theorem jacquetWeightIntegrability : JacquetWeightIntegrability.{u,v,b} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ _ R P U c χ σ ω s hc hi f hf
  obtain ⟨C,hC,r,hr⟩ := JacquetWeight.bound P hf c.long
  let ξ := ComplexDual.ofReal (P := P) (r • P.rho)
  obtain ⟨b,hb⟩ := exists_cone_sub ξ s
  refine ⟨max s b, fun y hy F => ?_⟩
  have hys : y ∈ P.positiveConeTranslate s :=
    fun α hα T hT => (le_max_left s b).trans_lt (hy α hα T hT)
  have hyb := hb y (fun α hα T hT => (le_max_right s b).trans_lt (hy α hα T hT))
  let F' := Ind P σ (y - ξ) c.long
    (flatTransport σ y (y - ξ) (Ind P σ y c.long⁻¹ F))
  have hc' : Continuous (fun n : c.domain => f (n.val⁻¹ * c.long)) :=
    (R.continuous_of_mem_adCoeffAlgebra hf).comp (continuous_subtype_val.inv.mul continuous_const)
  apply ((hi _ hyb F').norm.const_mul C).mono'
    (hc'.aestronglyMeasurable.mul (hi _ hys F).aestronglyMeasurable)
  refine Filter.Eventually.of_forall fun n => ?_
  let m : P.coverNbar (MonoidHom.id G) := ⟨c.long⁻¹ * (n : G)⁻¹ * c.long,
    hc ▸ (c.mem_domain _).mp (c.domain.inv_mem n.property)⟩
  have he : c.long * (m : G) = (n : G)⁻¹ * c.long := by dsimp [m]; group
  have hF : F'.val ((n : G)⁻¹ * c.long) =
      Complex.exp (ξ (P.inductionSplitCoord m)) • F.val ((n : G)⁻¹ * c.long) := by
    change (flatTransport σ y (y - ξ) (Ind P σ y c.long⁻¹ F)).val
      (c.long⁻¹ * ((n : G)⁻¹ * c.long)) = _
    rw [← mul_assoc, flatTransport_apply, sub_sub_cancel]
    change _ • F.val ((c.long⁻¹)⁻¹ * (m : G)) = _
    rw [inv_inv,he]
    rfl
  have hnorm : ‖integrand c χ ω F' n‖ =
      Real.exp (r * P.rho (P.inductionSplitCoord m)) * ‖integrand c χ ω F n‖ := by
    unfold integrand
    rw [hF, map_smul, smul_eq_mul, mul_assoc, norm_mul, Complex.norm_exp]
    change Real.exp ((↑(r * P.rho (P.inductionSplitCoord m)) : ℂ).re) * _ = _
    rw [Complex.ofReal_re]
  have hfm := hr m
  rw [he] at hfm
  change ‖f _ * integrand c χ ω F n‖ ≤ C * ‖integrand c χ ω F' n‖
  rw [norm_mul, hnorm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hfm (norm_nonneg _)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
