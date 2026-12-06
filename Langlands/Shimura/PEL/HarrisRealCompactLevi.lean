import Langlands.Group.StarPolarIwasawa
import Langlands.Shimura.PEL.HarrisRealParabolicProjection
import Langlands.Shimura.Unitary.HarrisRealMultiplierPositive
import Langlands.Shimura.Unitary.HarrisWittLeviCompact

/-! # Compact Levi coordinates of the Harris real line stabilizer -/

noncomputable section

open NumberField Matrix
open Langlands.Algebra.RankOneMatrix
open scoped Classical Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

private def unitPhase {𝕜 : Type*} [RCLike 𝕜] :
    𝕜ˣ →* Metric.sphere (0 : 𝕜) 1 where
  toFun z := ⟨‖(z : 𝕜)‖⁻¹ • (z : 𝕜), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv,
      Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (Units.ne_zero z))]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' z w := Subtype.ext (by
    change ‖((z * w : 𝕜ˣ) : 𝕜)‖⁻¹ • ((z * w : 𝕜ˣ) : 𝕜) =
      (‖(z : 𝕜)‖⁻¹ • (z : 𝕜)) * (‖(w : 𝕜)‖⁻¹ • (w : 𝕜))
    rw [Units.val_mul, norm_mul, mul_inv, smul_mul_smul_comm])

private theorem continuous_unitPhase {𝕜 : Type*} [RCLike 𝕜] :
    Continuous (unitPhase (𝕜 := 𝕜)) :=
  (((Units.continuous_val.norm).inv₀ (fun z => norm_ne_zero_iff.mpr (Units.ne_zero z))).smul
    Units.continuous_val).subtype_mk _

private theorem unitPhase_exp_real (t : ℝ) :
    unitPhase (Units.mk0 (Complex.exp (t : ℂ)) (Complex.exp_ne_zero _)) = 1 := by
  apply Subtype.ext
  change ‖Complex.exp (t : ℂ)‖⁻¹ • Complex.exp (t : ℂ) = 1
  rw [Complex.norm_exp, Complex.ofReal_re, ← Complex.ofReal_exp, Complex.real_smul,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.exp_ne_zero _), Complex.ofReal_one]

private def multiplierScale : ℝˣ →* ℝ where
  toFun ν := Real.sqrt |(ν : ℝ)|
  map_one' := by simp
  map_mul' ν η := by
    change Real.sqrt |(ν : ℝ) * (η : ℝ)| = _
    rw [abs_mul, Real.sqrt_mul (abs_nonneg _)]

private theorem multiplierScale_pos (ν : ℝˣ) : 0 < multiplierScale ν :=
  Real.sqrt_pos.2 (abs_pos.2 (Units.ne_zero ν))

private theorem continuous_multiplierScale : Continuous multiplierScale :=
  Real.continuous_sqrt.comp (continuous_abs.comp Units.continuous_val)

private def normalizeMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ℝˣ × (Matrix ι ι ℂ)ˣ →* Matrix ι ι ℂ where
  toFun q := (multiplierScale q.1)⁻¹ • (q.2 : Matrix ι ι ℂ)
  map_one' := by simp
  map_mul' q v := by
    change (multiplierScale (q.1 * v.1))⁻¹ • ((q.2 : Matrix ι ι ℂ) * v.2) = _
    rw [_root_.map_mul, mul_inv, smul_mul_smul_comm]

private theorem continuous_normalizeMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous (normalizeMatrix (ι := ι)) :=
  (((continuous_multiplierScale.comp continuous_fst).inv₀
    (fun q => (multiplierScale_pos q.1).ne')).smul (Units.continuous_val.comp continuous_snd))

private theorem normalizeMatrix_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝˣ × (Matrix ι ι ℂ)ˣ) (hν : ∀ _ : ι, 0 < (q.1 : ℝ))
    (hM : (q.2 : Matrix ι ι ℂ)ᴴ * q.2 = (q.1 : ℝ) • 1) :
    normalizeMatrix q ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change star ((multiplierScale q.1)⁻¹ • (q.2 : Matrix ι ι ℂ)) *
    ((multiplierScale q.1)⁻¹ • (q.2 : Matrix ι ι ℂ)) = 1
  rw [star_smul, star_trivial, smul_mul_smul_comm, Matrix.star_eq_conjTranspose, hM, ← mul_smul]
  ext i j
  have hp := hν i
  change (((Real.sqrt |(q.1 : ℝ)|)⁻¹ * (Real.sqrt |(q.1 : ℝ)|)⁻¹ *
    (q.1 : ℝ)) • (1 : Matrix ι ι ℂ)) i j = _
  rw [abs_of_pos hp, ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne', one_smul]

variable {r : ℕ}

local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "Mid" => Middle a b
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ
local notation "hr" => Nat.succ_pos r

/-- The unit circle of line phases, the real multiplier signs, and the unitary
matrices of the middle block and the nondistinguished blocks. -/
abbrev HarrisCompactLevi (r : ℕ) {I : Type*} (d : I) :=
  Metric.sphere (0 : ℂ) 1 × Metric.sphere (0 : ℝ) 1 ×
    Matrix.unitaryGroup (Middle (0 : Fin (r + 2)) (Fin.last (r + 1))) ℂ ×
    ({i : I // i ≠ d} → Matrix.unitaryGroup (Fin (r + 2)) ℂ)

instance compactSpace_harrisCompactLevi {I : Type*} (d : I) :
    CompactSpace (HarrisCompactLevi r d) := by
  let : CompactSpace (Matrix.unitaryGroup Mid ℂ) :=
    isCompact_iff_compactSpace.mp Langlands.Group.StarPolarCyclic.isCompact_unitaryGroup
  let : CompactSpace (Matrix.unitaryGroup (Fin (r + 2)) ℂ) :=
    isCompact_iff_compactSpace.mp Langlands.Group.StarPolarCyclic.isCompact_unitaryGroup
  infer_instance

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)

local notation "Places" => E →+* ℝ
local notation "place" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "H" => HarrisRealGroup (r + 2) Places place
local notation "P" => harrisRealIsotropicLineStabilizer D C hr
local notation "Pₘ" => harrisIsotropicLineStabilizer (I := Places) (d := place) hr
local notation "π" => harrisRealParabolicProjection D C

private def modelPoint (p : P) : Pₘ :=
  ⟨C.realSimilitudesEquiv D.totallyRealBasis (p : G), p.property⟩

private theorem modelPoint_multiplier (p : P) :
    (modelPoint D C p).val.val.2 = (π p).2.1 :=
  C.realSimilitudesEquiv_multiplier D.totallyRealBasis (p : G)

private theorem projection_middle_unitary (p : P) :
    normalizeMatrix ((π p).2.1, (π p).2.2.1) ∈ Matrix.unitaryGroup Mid ℂ := by
  have hν := modelPoint_multiplier D C p
  apply normalizeMatrix_mem_unitary
  · intro i
    change 0 < ((π p).2.1 : ℝ)
    rw [← hν]
    have ha : i.val.val ≠ 0 := fun h => i.property.1 (Fin.ext h)
    have hb : i.val.val ≠ r + 1 := fun h => i.property.2 (Fin.ext h)
    have hl := i.val.isLt
    exact harrisRealGroup_multiplier_positive (n := r + 2) (Nat.succ_pos (r + 1))
      (Or.inl (by omega)) (modelPoint D C p : H)
  · change (harrisParabolicMiddleBlock (modelPoint D C p) : Matrix Mid Mid ℂ)ᴴ *
      (harrisParabolicMiddleBlock (modelPoint D C p) : Matrix Mid Mid ℂ) =
      ((π p).2.1 : ℝ) • 1
    rw [← hν]
    exact harrisParabolicMiddleBlock_signature (modelPoint D C p)

private theorem projection_other_unitary (p : P) (i : {i : Places // i ≠ place}) :
    normalizeMatrix ((π p).2.1, (π p).2.2.2 i) ∈ Matrix.unitaryGroup (Fin (r + 2)) ℂ := by
  have hν := modelPoint_multiplier D C p
  apply normalizeMatrix_mem_unitary
  · intro _
    change 0 < ((π p).2.1 : ℝ)
    rw [← hν]
    exact harrisRealGroup_multiplier_positive (Nat.succ_pos (r + 1)) (Or.inr ⟨i.val, i.property⟩)
      (modelPoint D C p : H)
  · change (harrisMatrixAt i.val (modelPoint D C p : H) : Mat)ᴴ *
      (harrisMatrixAt i.val (modelPoint D C p : H) : Mat) = ((π p).2.1 : ℝ) • 1
    rw [← hν]
    exact harrisParabolicOtherBlock_signature (modelPoint D C p) i.property

set_option maxHeartbeats 600000 in
/-- The homomorphism collecting the compact coordinates of the real line stabilizer. -/
def harrisRealCompactLevi : P →* HarrisCompactLevi r place where
  toFun p :=
    (unitPhase (π p).1, unitPhase (π p).2.1,
      ⟨normalizeMatrix ((π p).2.1, (π p).2.2.1), projection_middle_unitary D C p⟩,
      fun i => ⟨normalizeMatrix ((π p).2.1, (π p).2.2.2 i), projection_other_unitary D C p i⟩)
  map_one' := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (funext fun i => ?_)))
    · change unitPhase (π 1).1 = 1
      simp
    · change unitPhase (π 1).2.1 = 1
      simp
    · apply Subtype.ext
      change normalizeMatrix ((π 1).2.1, (π 1).2.2.1) = 1
      rw [map_one π]
      exact map_one normalizeMatrix
    · apply Subtype.ext
      change normalizeMatrix ((π 1).2.1, (π 1).2.2.2 i) = 1
      rw [map_one π]
      exact map_one normalizeMatrix
  map_mul' p q := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (funext fun i => ?_)))
    · change unitPhase (π (p * q)).1 = unitPhase (π p).1 * unitPhase (π q).1
      simp
    · change unitPhase (π (p * q)).2.1 = unitPhase (π p).2.1 * unitPhase (π q).2.1
      simp
    · apply Subtype.ext
      change normalizeMatrix ((π (p * q)).2.1, (π (p * q)).2.2.1) =
        normalizeMatrix ((π p).2.1, (π p).2.2.1) * normalizeMatrix ((π q).2.1, (π q).2.2.1)
      rw [_root_.map_mul π]
      exact _root_.map_mul (normalizeMatrix (ι := Mid)) ((π p).2.1, (π p).2.2.1)
        ((π q).2.1, (π q).2.2.1)
    · apply Subtype.ext
      change normalizeMatrix ((π (p * q)).2.1, (π (p * q)).2.2.2 i) =
        normalizeMatrix ((π p).2.1, (π p).2.2.2 i) * normalizeMatrix ((π q).2.1, (π q).2.2.2 i)
      rw [_root_.map_mul π]
      exact _root_.map_mul (normalizeMatrix (ι := Fin (r + 2))) ((π p).2.1, (π p).2.2.2 i)
        ((π q).2.1, (π q).2.2.2 i)

theorem continuous_harrisRealCompactLevi : Continuous (harrisRealCompactLevi D C) := by
  have h := continuous_harrisRealParabolicProjection D C
  exact (continuous_unitPhase.comp h.fst).prodMk ((continuous_unitPhase.comp h.snd.fst).prodMk
    ((continuous_normalizeMatrix.comp (h.snd.fst.prodMk h.snd.snd.fst)).subtype_mk _ |>.prodMk
      (continuous_pi fun i =>
        (continuous_normalizeMatrix.comp (h.snd.fst.prodMk
          ((continuous_apply i).comp h.snd.snd.snd))).subtype_mk _)))

/-- The absolute similitude scale, independent of the isotropic-line phase. -/
def harrisRealLeviScale : P →* ℝ :=
  multiplierScale.comp ((MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp π))

theorem harrisRealLeviScale_pos (p : P) : 0 < harrisRealLeviScale D C p :=
  multiplierScale_pos (π p).2.1

theorem continuous_harrisRealLeviScale : Continuous (harrisRealLeviScale D C) :=
  continuous_multiplierScale.comp (continuous_harrisRealParabolicProjection D C).snd.fst

theorem harrisRealRankOneTwist_eq_exp_log_scale (s : ℂ) (p : P) :
    (harrisRealRankOneTwist D C hr s p : ℂ) =
      Complex.exp (s * ((Real.log ‖((π p).1 : ℂ)‖ -
        Real.log (harrisRealLeviScale D C p) : ℝ) : ℂ)) := by
  change Complex.exp (s * (harrisIsotropicLineLogModulus hr (modelPoint D C p) : ℂ)) = _
  change Complex.exp (s * ((Real.log ‖((π p).1 : ℂ)‖ -
    Real.log |((modelPoint D C p).val.val.2 : ℝ)| / 2 : ℝ) : ℂ)) =
    Complex.exp (s * ((Real.log ‖((π p).1 : ℂ)‖ - Real.log (Real.sqrt |((π p).2.1 : ℝ)|) : ℝ) : ℂ))
  rw [modelPoint_multiplier D C p, Real.log_sqrt (abs_nonneg _)]

/-- The compact coordinates and absolute scale are trivial on the positive and
relative split exponentials. -/
def HarrisRealCompactLeviStatement : Prop :=
  (∀ (Y : D.realLieAlgebra) (hY : HarrisRealPositiveDirection D C Y) (t : ℝ),
    harrisRealCompactLevi D C (harrisRealPositivePoint D C hY t) = 1 ∧
      harrisRealLeviScale D C (harrisRealPositivePoint D C hY t) = 1) ∧
  (∀ t : ℝ, harrisRealCompactLevi D C (harrisRealSplitPoint D C t) = 1 ∧
    harrisRealLeviScale D C (harrisRealSplitPoint D C t) = 1)

private theorem compactLevi_eq_one_of_projection {p : P} {t : ℝ}
    (hp : π p = (Units.mk0 (Complex.exp (t : ℂ)) (Complex.exp_ne_zero _), 1, 1, 1)) :
    harrisRealCompactLevi D C p = 1 ∧ harrisRealLeviScale D C p = 1 := by
  refine ⟨Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (funext fun i => ?_))), ?_⟩
  · change unitPhase (π p).1 = 1
    rw [hp]
    exact unitPhase_exp_real t
  · change unitPhase (π p).2.1 = 1
    rw [hp]
    exact map_one unitPhase
  · apply Subtype.ext
    change normalizeMatrix ((π p).2.1, (π p).2.2.1) = 1
    rw [hp]
    exact map_one normalizeMatrix
  · apply Subtype.ext
    change normalizeMatrix ((π p).2.1, (π p).2.2.2 i) = 1
    rw [hp]
    exact map_one normalizeMatrix
  · change multiplierScale (π p).2.1 = 1
    rw [hp]
    exact map_one multiplierScale

theorem harrisRealCompactLeviStatement : HarrisRealCompactLeviStatement D C := by
  obtain ⟨hpos, hsplit⟩ := harrisRealParabolicProjectionStatement D C
  refine ⟨fun Y hY t => compactLevi_eq_one_of_projection D C (t := 0) ?_,
    fun t => compactLevi_eq_one_of_projection D C (hsplit t)⟩
  rw [hpos Y hY t]
  exact Prod.ext (Units.ext (by simp)) rfl

end Langlands.Shimura.KottwitzReal
