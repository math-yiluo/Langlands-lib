import Langlands.Endoscopy.EllipticSL2.RealOrbit
import Langlands.Endoscopy.EllipticSL2.TorusExtension
import Langlands.Endoscopy.EllipticSL2.LocalProof

/-! # Real elliptic transfer through the singular elements -/

noncomputable section

open scoped MatrixGroups ContDiff QuadraticAlgebra
open MeasureTheory

namespace Langlands.Endoscopy.EllipticSL2.RealSheets

attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup torus_compact sl2_locallyCompact

variable {d : ℝ} [Fact (¬ IsSquare d)] {z : Torus d}

lemma negative (d : ℝ) [Fact (¬ IsSquare d)] : d < 0 :=
  lt_of_not_ge (mt Real.isSquare_iff.mpr Fact.out)

lemma neg_one_not_norm (d : ℝ) [Fact (¬ IsSquare d)] : (-1 : ℝˣ) ∉ normSubgroup d := by
  change (-1 : ℝˣ) ∉ (Units.map (Algebra.norm ℝ (S := Extension d))).range
  rw [real_norm_range, Units.mem_posSubgroup]
  norm_num

lemma weight_neg_one (d : ℝ) [Fact (¬ IsSquare d)] : normWeight d (-1) = -1 := by
  rw [normWeight, dite_eq_left (by norm_num), (localStatement.2.1 d).2, Units.val_mk0]
  norm_num

theorem signed_discriminant (hz : z.val.val.im ≠ 0) :
    normWeight d z.val.val.im * (Real.sqrt |torusDiscriminant z| : ℂ) =
      2 * (Real.sqrt (-d) : ℂ) * (z.val.val.im : ℂ) := by
  have hd := negative d
  have hab : |torusDiscriminant z| = 2 ^ 2 * (-d) * z.val.val.im ^ 2 := by
    unfold torusDiscriminant
    rw [abs_of_neg (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 4) hd) (sq_pos_of_ne_zero hz))]
    ring
  rw [hab, Real.sqrt_mul (mul_nonneg (sq_nonneg _) (neg_nonneg.mpr hd.le)),
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), Real.sqrt_sq_eq_abs,
    normWeight, dite_eq_left hz,
    (localStatement.2.1 d).2, Units.val_mk0]
  rcases lt_or_gt_of_ne hz with h | h
  · rw [ite_eq_right h.not_gt, abs_of_neg h]
    push_cast
    ring
  · rw [ite_eq_left h, abs_of_pos h]
    push_cast
    ring

omit [Fact (¬ IsSquare d)] in
theorem coords_continuous (d : ℝ) :
    Continuous (fun z : Torus d => (z.val.val.re, z.val.val.im)) := by
  refine Continuous.prodMk ?_ (torus_im_continuous d)
  change Continuous (fun z : Torus d => (embed d z).val 0 0)
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous.comp
    (embed_isEmbedding d).continuous).matrix_elem 0 0

variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))] [MeasurableSpace (Torus d)]
  (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure] (dt : Measure (Torus d)) (L : ℂ) (t : ℝˣ)
  {f : (ℝ × ℝ) × (ℝ × ℝ) → ℂ}

/-- A smooth formula on the ambient real plane, including the two singular points. -/
def transferPlane (f : (ℝ × ℝ) × (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) : ℂ :=
  normWeight d (t : ℝ) * L * 2 * (Real.sqrt (-d) : ℂ) *
    ((RealPlane.scale μ (negative d) : ℝ) : ℂ) / (dt.real Set.univ : ℂ) * integral d f p

/-- Ordinary transfer on the norm-one ellipse. -/
def transfer (f : (ℝ × ℝ) × (ℝ × ℝ) → ℂ) (z : Torus d) : ℂ :=
  transferPlane μ dt L t f (z.val.val.re, z.val.val.im)

theorem transferPlane_smooth (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (transferPlane μ dt L t f) :=
  contDiff_const.mul (integral_smooth (negative d).le hf hc)

theorem transfer_continuous (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Continuous (transfer μ dt L t f) :=
  (transferPlane_smooth μ dt L t hf hc).continuous.comp (coords_continuous d)

theorem transfer_regular (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hz : z.val.val.im ≠ 0) :
    transfer μ dt L t f z = regularTransfer μ dt (restrict f) AbsoluteValue.abs L t (-1) z := by
  have h := groupOrbit_difference μ (negative d) hz hf hc
  simp only [Complex.real_smul] at h
  rw [regularTransfer_expand μ dt L t (localStatement.2.1 d).1 (neg_one_not_norm d) hz,
    mul_assoc L, show AbsoluteValue.abs (torusDiscriminant z) = |torusDiscriminant z| from rfl,
    signed_discriminant hz, ← sub_div]
  change transferPlane μ dt L t f _ = _ * (_ *
    ((groupOrbit μ (restrict f) (embed d z) - groupOrbit μ (restrict f) (scaled z (-1))) / _))
  unfold transferPlane
  rw [div_mul_eq_mul_div, mul_assoc _ _ (integral d f _), ← h]
  ring

theorem transfer_inv (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (z : Torus d) :
    transfer μ dt L t f z⁻¹ = transfer μ dt L t f z := by
  have h := transfer_continuous μ dt L t hf hc
  refine congrFun (eq_of_eqOn_regular (h.comp continuous_inv) h ?_) z
  intro w hw
  have hi : (w⁻¹).val.val.im ≠ 0 := by rw [torus_inv_val]; simpa using hw
  rw [Function.comp_apply, transfer_regular μ dt L t hf hc hi, transfer_regular μ dt L t hf hc hw,
    regularTransfer_inv μ dt _ _ L t (localStatement.2.1 d).1 (neg_one_not_norm d)]

variable {u : ℝˣ} {m : RegularMeasures d u}

theorem transfers_iff (hu : u ∉ normSubgroup d) (h : ∀ z hz, CompatibleOrbits μ dt (m z hz))
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) {g : Torus d → ℂ} (hg : Continuous g) :
    Transfers (restrict f) AbsoluteValue.abs L t m g ↔ g = transfer μ dt L t f := by
  rw [transfers_iff_regularTransfer AbsoluteValue.abs L t (localStatement.2.1 d).1 hu
    (neg_one_not_norm d) h (restrict_continuous hf.continuous) (restrict_compact hc)]
  constructor
  · intro he
    exact eq_of_eqOn_regular hg (transfer_continuous μ dt L t hf hc) fun w hw =>
      (he w hw).trans (transfer_regular μ dt L t hf hc hw).symm
  · rintro rfl w hw
    exact transfer_regular μ dt L t hf hc hw

theorem transfersRoot_iff_eq (hu : u ∉ normSubgroup d)
    (h : ∀ z hz, CompatibleOrbits μ dt (m z hz)) (hL : L ^ 2 = -1)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) {g : Torus d → ℂ} (hg : Continuous g) :
    TransfersRoot (restrict f) AbsoluteValue.abs L t m
      (genuineEquiv (localStatement.2.1 d).1 g) ↔ g = transfer μ dt L t f := by
  rw [transfersRoot_iff _ _ _ _ _ _ (hL.trans (weight_neg_one d).symm),
    transfers_iff μ dt L t hu h hf hc hg]

theorem transfersAuxiliary_iff_eq (hu : u ∉ normSubgroup d)
    (h : ∀ z hz, CompatibleOrbits μ dt (m z hz)) (hL : L ^ 2 = -1)
    (ρ χ : (Extension d)ˣ →* ℂˣ) (θ : Torus d →* ℂˣ) (s : ℝˣ)
    (hχ : IsChi d χ) (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) {g : Torus d → ℂ} (hg : Continuous g) :
    TransfersAuxiliary (restrict f) AbsoluteValue.abs L t ρ χ θ s m
      (auxiliaryComparison ρ (localStatement.2.1 d).1
        (genuineEquiv (localStatement.2.1 d).1 g)) ↔ g = transfer μ dt L t f := by
  rw [transfersAuxiliary_iff _ _ _ _ ρ χ θ s _ _ hχ hθ,
    transfersRoot_iff_eq μ dt L t hu h hL hf hc hg]

end Langlands.Endoscopy.EllipticSL2.RealSheets
