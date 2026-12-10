import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentPairOpenCellContinuation
import Langlands.Representation.NormalizedIntertwining.Archimedean.TwoBlockOpenCellDuality
import Langlands.Representation.GodementJacquet.TwoBlockDualParabolicIntegral

/-!
# Continuation after exchanging the two blocks

The inverse-transpose pullback exchanges the two negative inducing exponents.
A common determinant twist restores the parameters `(0, -u)`. The transpose
and negation of the rectangular variable preserve the given product measure.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Matrix
open scoped Manifold ContDiff NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.HarmonicAnalysis
open Langlands.RankinSelberg Langlands.GodementJacquet
open Langlands.Global.CuspidalPairEisenstein
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet.OpenCell

variable {K : Type} [RCLike K]

local notation "G[" r "," t "]" => GeneralLinear (r + t + 2) K
local notation "S[" r "," t "]" => Matrix (Fin ((r + 1) + (t + 1))) (Fin ((r + 1) + (t + 1))) K
local notation "E[" r "," t "]" => GeneralLinear.reindex (R := K) (twoBlockRowIndex r t)

open scoped Matrix.Norms.Operator in
private theorem contMDiff_reindex {a b : ℕ} (e : Fin a ≃ Fin b) :
    ContMDiff (matrixModel K a) (matrixModel K b) ∞ (GeneralLinear.reindex (R := K) e) := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  let R := (Matrix.reindexLinearEquiv ℝ K e e).toLinearMap.toContinuousLinearMap
  exact R.contDiff.contMDiff.comp Units.contMDiff_val

open scoped Matrix.Norms.Operator in
private theorem contMDiff_duality (r t : ℕ) :
    ContMDiff (matrixModel K (t + r + 2)) (matrixModel K (r + t + 2)) ∞ (twoBlockDuality K r t) := by
  have h (n : ℕ) : ContMDiff (matrixModel K n) (matrixModel K n) ∞ (inverseTranspose n K) := by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    let T := (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ K).toContinuousLinearEquiv
    exact T.contDiff.contMDiff.comp
      (Units.contMDiff_val.comp (contMDiff_inv (matrixModel K n) ∞))
  exact (h _).comp (contMDiff_reindex (K := K) _)

open Classical in
private def unitLift {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : GeneralLinear n K :=
  if h : IsUnit A then h.unit else 1

private theorem unitLift_val {n : ℕ} (h : GeneralLinear n K) : unitLift h.val = h := by
  simp [unitLift, h.isUnit]

open scoped Matrix.Norms.Operator in
private theorem contMDiffOn_unitLift (n : ℕ) :
    ContMDiffOn 𝓘(ℝ, Matrix (Fin n) (Fin n) K) (matrixModel K n) ∞
      (unitLift (K := K) (n := n)) {A | IsUnit A} := by
  have hemb : Topology.IsOpenEmbedding
      (Units.val : GeneralLinear n K → Matrix (Fin n) (Fin n) K) := Units.isOpenEmbedding_val
  have h := contMDiffOn_isOpenEmbedding_symm (I := matrixModel K n) (n := ∞) hemb
  rw [range_val_eq_setOf_isUnit] at h
  refine h.congr ?_
  rintro _ ⟨g, rfl⟩
  rw [unitLift_val, hemb.toOpenPartialHomeomorph_left_inv]

open scoped Matrix.Norms.Operator in
private theorem contDiffOn_dualityMatrix (r t : ℕ) :
    ContDiffOn ℝ ∞ (fun A => (twoBlockDuality K r t (unitLift A)).val)
      {A | IsUnit A} := by
  rw [← contMDiffOn_iff_contDiffOn]
  have hval : ContMDiff (matrixModel K (r + t + 2))
      𝓘(ℝ, Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K) ∞
      (Units.val : G[r,t] → _) := Units.contMDiff_val
  exact (hval.comp (contMDiff_duality (K := K) r t)).comp_contMDiffOn
    (contMDiffOn_unitLift (K := K) (t + r + 2))

private def detPower {n : ℕ} (u : ℂ) (g : GeneralLinear n K) : ℂ :=
  (Shahidi.complexPower (normalizedDeterminantAbs K n) u g : ℂ)

private theorem detPower_mul {n : ℕ} (u : ℂ) (g h : GeneralLinear n K) :
    detPower u (g * h) = detPower u g * detPower u h :=
  congrArg Units.val (map_mul (Shahidi.complexPower (normalizedDeterminantAbs K n) u) g h)

private theorem detPower_differentiable {n : ℕ} (g : GeneralLinear n K) :
    Differentiable ℂ (fun u => detPower u g) :=
  differentiable_id.const_cpow (.inl (by exact_mod_cast Units.ne_zero (normalizedDeterminantAbs K n g)))

private theorem detPower_exp {n : ℕ} (u : ℂ) (g : GeneralLinear n K) :
    detPower u g = Complex.exp
      ((Real.log (‖g.val.det‖ ^ Module.finrank ℝ K) : ℂ) * u) := by
  have hp : 0 < ‖g.val.det‖ ^ Module.finrank ℝ K :=
    pow_pos (norm_pos_iff.mpr (show g.val.det ≠ 0 from (determinant g).ne_zero)) _
  rw [detPower, Shahidi.complexPower_apply, normalizedDeterminantAbs_apply,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') u, Complex.ofReal_log hp.le]

private theorem det_reindex_val {a b : ℕ} (e : Fin a ≃ Fin b) (g : GeneralLinear a K) :
    ((GeneralLinear.reindex e g : GeneralLinear b K).val).det = g.val.det :=
  Matrix.det_reindex_self e g.val

open scoped Matrix.Norms.Elementwise in
private theorem smooth_log_det (n : ℕ) :
    ContDiffOn ℝ ∞ (fun A : Matrix (Fin n) (Fin n) K =>
      (Real.log (‖A.det‖ ^ Module.finrank ℝ K) : ℂ)) {A | IsUnit A} := by
  have hdet : ContDiff ℝ ∞ (fun A : Matrix (Fin n) (Fin n) K => A.det) := by
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    exact ContDiff.sum fun σ _ => contDiff_const.mul
      (contDiff_prod fun i _ =>
        (Matrix.entryLinearMap ℝ K (σ i) i).toContinuousLinearMap.contDiff)
  intro A hA
  have hne := ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
  have hp := pow_ne_zero (Module.finrank ℝ K) (norm_ne_zero_iff.mpr hne)
  have hlog := (Real.contDiffAt_log.mpr hp).comp A ((hdet.contDiffAt.norm ℝ hne).pow _)
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp A hlog).contDiffWithinAt

private def dualSection {r t : ℕ} (f : ℂ → G[r,t] → ℂ) (u : ℂ) (h : G[t,r]) : ℂ :=
  detPower (-u) h * f u (twoBlockDuality K r t h)

open scoped Matrix.Norms.Elementwise in
private theorem dualSection_smooth {r t : ℕ} (f : ℂ → G[r,t] → ℂ)
    (hf : ContDiffOn ℝ ∞ (fun z : ℂ × S[r,t] =>
      unitsExtension (fun M => f z.1 ((E[r,t]).symm M)) z.2)
      (univ ×ˢ {M | IsUnit M})) :
    ContDiffOn ℝ ∞ (fun z : ℂ × S[t,r] =>
      unitsExtension (fun M => dualSection f z.1 ((E[t,r]).symm M)) z.2)
      (univ ×ˢ {M | IsUnit M}) := by
  let P (A : S[t,r]) :=
    ((E[r,t]) (twoBlockDuality K r t ((E[t,r]).symm (unitLift A)))).val
  have hP : ContDiffOn ℝ ∞ P {A | IsUnit A} := by
    let M₁ := Matrix (Fin (t + r + 2)) (Fin (t + r + 2)) K
    let M₂ := Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K
    let instN₁ : NormedAddCommGroup M₁ := Matrix.linftyOpNormedAddCommGroup
    let instSN₁ : SeminormedAddCommGroup M₁ := Matrix.linftyOpSeminormedAddCommGroup
    let instV₁ : NormedSpace ℝ M₁ := Matrix.linftyOpNormedSpace
    let instN₂ : NormedAddCommGroup M₂ := Matrix.linftyOpNormedAddCommGroup
    let instSN₂ : SeminormedAddCommGroup M₂ := Matrix.linftyOpSeminormedAddCommGroup
    let instV₂ : NormedSpace ℝ M₂ := Matrix.linftyOpNormedSpace
    let e₁ := (twoBlockRowIndex t r).symm
    let e₂ := twoBlockRowIndex r t
    let R : S[t,r] →ₗ[ℝ] M₁ := (Matrix.reindexLinearEquiv ℝ K e₁ e₁).toLinearMap
    let L : M₂ →ₗ[ℝ] S[r,t] := (Matrix.reindexLinearEquiv ℝ K e₂ e₂).toLinearMap
    have hR : MapsTo R {A : S[t,r] | IsUnit A} {A : M₁ | IsUnit A} := by
      rintro _ ⟨g, rfl⟩
      exact ((E[t,r]).symm g).isUnit
    refine (L.toContinuousLinearMap.contDiff.comp_contDiffOn
      ((contDiffOn_dualityMatrix (K := K) r t).comp
        R.toContinuousLinearMap.contDiff.contDiffOn hR)).congr ?_
    rintro _ ⟨g, rfl⟩
    change P g.val = (E[r,t] (twoBlockDuality K r t
      (unitLift ((E[t,r]).symm g).val))).val
    dsimp only [P]
    rw [unitLift_val, unitLift_val]
  have hp : MapsTo (fun z : ℂ × S[t,r] => (z.1, P z.2))
      (univ ×ˢ {M | IsUnit M}) (univ ×ˢ {M | IsUnit M}) :=
    fun _ _ => ⟨trivial, Units.isUnit _⟩
  have hsnd : MapsTo Prod.snd ((univ : Set ℂ) ×ˢ {M : S[t,r] | IsUnit M}) {M | IsUnit M} :=
    fun _ h => h.2
  have hF := hf.comp (contDiff_fst.contDiffOn.prodMk (hP.comp contDiff_snd.contDiffOn hsnd)) hp
  have hL := (smooth_log_det (K := K) ((t + 1) + (r + 1))).comp
    contDiff_snd.contDiffOn hsnd
  have hu : ContDiff ℝ ∞ (fun z : ℂ × S[t,r] => -z.1) := contDiff_fst.neg
  have he : ContDiff ℝ ∞ Complex.exp :=
    (Complex.contDiff_exp (n := ∞)).restrict_scalars (𝕜' := ℂ) ℝ
  refine ((he.comp_contDiffOn (hL.mul hu.contDiffOn)).mul hF).congr ?_
  rintro ⟨u, M⟩ ⟨_, ⟨M, rfl⟩⟩
  simp only [Function.comp_apply, P, unitLift_val, unitsExtension_val,
    MulEquiv.symm_apply_apply, dualSection, detPower_exp]
  have hdet : (((E[t,r]).symm M).val).det = M.val.det :=
    det_reindex_val (twoBlockRowIndex t r).symm M
  rw [hdet]

private theorem twist_inv (p : Kˣ →* ℂˣ) (z : ℂ) (a : Kˣ) :
    (twistUnitCharacter p z a⁻¹ : ℂ) = (twistUnitCharacter p⁻¹ (-z) a : ℂ) := by
  simp only [twistUnitCharacter_apply, map_inv, MonoidHom.inv_apply, Units.val_inv_eq_inv_val,
    Complex.cpow_neg]
  rw [_root_.mul_inv_rev, mul_comm]

private theorem twist_add (p : Kˣ →* ℂˣ) (z u : ℂ) (a : Kˣ) :
    (Shahidi.complexPower (normalizedAbsUnits K) u a : ℂ) * (twistUnitCharacter p z a : ℂ) =
      (twistUnitCharacter p (u + z) a : ℂ) := by
  have ha : (↑↑↑(normalizedAbsUnits K a) : ℂ) ≠ 0 := by
    exact_mod_cast Units.ne_zero (normalizedAbsUnits K a)
  simp only [Shahidi.complexPower_apply, twistUnitCharacter_apply, Complex.cpow_add _ _ ha]
  ring

private theorem dualSection_covariant {r t : ℕ} (p q : Kˣ →* ℂˣ) (f : ℂ → G[r,t] → ℂ)
    (hf : ∀ u (b : (blockShape r t).parabolic K) h, f u (b.val * h) =
      (twistUnitCharacter p (((t : ℂ) + 1) / 2)
        (determinant (levi₁ ((blockShape r t).leviProjection K b))) : ℂ) *
      (twistUnitCharacter q (-u - ((r : ℂ) + 1) / 2)
        (determinant (levi₂ ((blockShape r t).leviProjection K b))) : ℂ) * f u h)
    (u : ℂ) (b : (blockShape t r).parabolic K) (h : G[t,r]) :
    dualSection f u (b.val * h) =
      (twistUnitCharacter q⁻¹ (((r : ℂ) + 1) / 2)
        (determinant (levi₁ ((blockShape t r).leviProjection K b))) : ℂ) *
      (twistUnitCharacter p⁻¹ (-u - ((t : ℂ) + 1) / 2)
        (determinant (levi₂ ((blockShape t r).leviProjection K b))) : ℂ) * dualSection f u h := by
  let a := determinant (levi₁ ((blockShape t r).leviProjection K b))
  let d := determinant (levi₂ ((blockShape t r).leviProjection K b))
  let P := Shahidi.complexPower (normalizedAbsUnits K) (-u)
  have hdet : determinant b.val = a * d := Units.ext (OpenCell.det_parabolic b)
  have hweight : detPower (-u) b.val = (P a : ℂ) * (P d : ℂ) := by
    change (P (determinant b.val) : ℂ) = _
    rw [hdet, map_mul, Units.val_mul]
  have hdual := (twoBlockOpenCellDuality (K := K) r t).1 b
  have hcov := hf u (twoBlockDualParabolic b) (twoBlockDuality K r t h)
  rw [hdual.1, hdual.2, twist_inv, twist_inv] at hcov
  change f u (twoBlockDuality K r t b.val * twoBlockDuality K r t h) = _ at hcov
  rw [dualSection, detPower_mul, hweight, map_mul, hcov, dualSection]
  change (P a * P d) * detPower (-u) h *
      ((twistUnitCharacter p⁻¹ (-(((t : ℂ) + 1) / 2)) d : ℂ) *
        (twistUnitCharacter q⁻¹ (-(-u - ((r : ℂ) + 1) / 2)) a : ℂ) *
        f u (twoBlockDuality K r t h)) = _
  calc
    _ = ((P a : ℂ) * twistUnitCharacter q⁻¹ (-(-u - ((r : ℂ) + 1) / 2)) a) *
        ((P d : ℂ) * twistUnitCharacter p⁻¹ (-(((t : ℂ) + 1) / 2)) d) *
        (detPower (-u) h * f u (twoBlockDuality K r t h)) := by ring
    _ = _ := by
      dsimp only [P]
      rw [twist_add, twist_add,
        show -u + -(-u - ((r : ℂ) + 1) / 2) = ((r : ℂ) + 1) / 2 by ring,
        show -u + -(((t : ℂ) + 1) / 2) = -u - ((t : ℂ) + 1) / 2 by ring]

private theorem detPower_openCell {r t : ℕ} (u : ℂ) (g : G[r,t])
    (X : Matrix (Fin (t + 1)) (Fin (r + 1)) K) :
    detPower u (openCellWeyl K r t * openCellUnipotent K r t X * g) = detPower u g := by
  rw [detPower_mul, detPower_exp u (openCellWeyl K r t * openCellUnipotent K r t X),
    norm_det_openCell, one_pow, Real.log_one, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_mul]

open scoped Matrix.Norms.Elementwise in
variable (K) in
/-- Continuation with the first block no larger than the second. -/
def SegmentPairExchangedOpenCellFor [MeasurableSpace K] : Prop :=
  ∀ (r t : ℕ) (p q : Kˣ →* ℂˣ) (shift : ℂ) (D : ℂ → ℂ),
    r ≤ t → SegmentPairOpenCellContinuationFor t r q⁻¹ p⁻¹ shift D →
    ∀ (μ : AdditiveHaarMeasure K) [SigmaFinite μ.measure] (g : G[r,t]) (f : ℂ → G[r,t] → ℂ),
      ContDiffOn ℝ ∞ (fun z : ℂ × S[r,t] =>
        unitsExtension (fun M => f z.1 ((E[r,t]).symm M)) z.2)
        (univ ×ˢ {M | IsUnit M}) →
      (∀ h, Differentiable ℂ (fun u => f u h)) →
      (∀ u (b : (blockShape r t).parabolic K) h, f u (b.val * h) =
        (twistUnitCharacter p (((t : ℂ) + 1) / 2)
          (determinant (levi₁ ((blockShape r t).leviProjection K b))) : ℂ) *
        (twistUnitCharacter q (-u - ((r : ℂ) + 1) / 2)
          (determinant (levi₂ ((blockShape r t).leviProjection K b))) : ℂ) * f u h) →
      ∃ H : ℂ → ℂ, Differentiable ℂ H ∧
        ∀ u, 0 < (segmentPairDeterminantExponent r t (u + shift)).re →
          Integrable (fun X => f u (openCellWeyl K r t * openCellUnipotent K r t X * g))
            (rectangularMeasure μ (t + 1) (r + 1)) ∧
          H u = segmentPairRegularizer D r t u *
            ∫ X, f u (openCellWeyl K r t * openCellUnipotent K r t X * g)
              ∂(rectangularMeasure μ (t + 1) (r + 1))

set_option maxHeartbeats 1500000 in
theorem segmentPairExchangedOpenCell [MeasurableSpace K] [BorelSpace K] :
    SegmentPairExchangedOpenCellFor K := by
  intro r t p q shift D hrt hcont μ hμ g f hs hd hp
  let g' := twoBlockDualRightArgument g
  let ν := rectangularMeasure μ (r + 1) (t + 1)
  have hol (h : G[t,r]) : Differentiable ℂ (fun u => dualSection f u h) :=
    ((detPower_differentiable h).comp differentiable_id.neg).mul (hd (twoBlockDuality K r t h))
  obtain ⟨H, holH, hH⟩ := hcont hrt ν g' (dualSection f) (dualSection_smooth f hs)
    hol (dualSection_covariant p q f hp)
  let proper : ProperSpace K := FiniteDimensional.proper ℝ K
  have hμneg : μ.measure.IsNegInvariant := inferInstance
  have hrowMeas : MeasurableNeg (Fin (r + 1) → K) := ⟨Measurable.of_eval
    fun j => measurable_neg.comp (measurable_pi_apply j)⟩
  have hrow : (Measure.pi (fun _ : Fin (r + 1) => μ.measure)).IsNegInvariant :=
    Measure.pi.isNegInvariant _
  have hneg : (rectangularMeasure μ (t + 1) (r + 1)).IsNegInvariant := by
    change (Measure.pi (fun _ : Fin (t + 1) => Measure.pi (fun _ : Fin (r + 1) => μ.measure))).IsNegInvariant
    exact Measure.pi.isNegInvariant _
  let e := (transposeMeasurableEquiv (F := K) (r + 1) (t + 1)).trans
    (MeasurableEquiv.neg (Matrix (Fin (t + 1)) (Fin (r + 1)) K))
  have he : MeasurePreserving e ν (rectangularMeasure μ (t + 1) (r + 1)) :=
    (Measure.measurePreserving_neg _).comp (measurePreserving_transpose_rectangularMeasure μ _ _)
  refine ⟨fun u => detPower u g' * H u, (detPower_differentiable g').mul holH, fun u hu => ?_⟩
  have hh : 0 < (segmentPairDeterminantExponent t r (u + shift)).re := by
    simpa only [segmentPairDeterminantExponent, add_comm (t : ℂ) r] using hu
  have hreg : segmentPairRegularizer D t r u = segmentPairRegularizer D r t u := by
    simp only [segmentPairRegularizer, min_comm t r, add_comm (t : ℂ) r]
  let F (X : Matrix (Fin (t + 1)) (Fin (r + 1)) K) :=
    f u (openCellWeyl K r t * openCellUnipotent K r t X * g)
  let F' (X : Matrix (Fin (r + 1)) (Fin (t + 1)) K) :=
    dualSection f u (openCellWeyl K t r * openCellUnipotent K t r X * g')
  have hF (X : Matrix (Fin (r + 1)) (Fin (t + 1)) K) :
      F' X = detPower (-u) g' * F (e X) := by
    dsimp only [F', dualSection]
    rw [detPower_openCell, (twoBlockOpenCellDuality (K := K) r t).2 g X]
    rfl
  have hc : detPower u g' * detPower (-u) g' = 1 := by
    simp only [detPower, Shahidi.complexPower_apply, Complex.cpow_neg]
    exact mul_inv_cancel₀ (Complex.cpow_ne_zero_iff.mpr (.inl (by
      exact_mod_cast Units.ne_zero (normalizedDeterminantAbs K (t + r + 2) g'))))
  have hscaled (X : Matrix (Fin (r + 1)) (Fin (t + 1)) K) :
      detPower u g' * F' X = F (e X) := by rw [hF, ← mul_assoc, hc, one_mul]
  refine ⟨(he.integrable_comp_emb e.measurableEmbedding).mp
    (((hH u hh).1.const_mul (detPower u g')).congr (Filter.Eventually.of_forall hscaled)), ?_⟩
  change detPower u g' * H u =
    segmentPairRegularizer D r t u * ∫ X, F X ∂(rectangularMeasure μ (t + 1) (r + 1))
  rw [(hH u hh).2, hreg, mul_left_comm, ← integral_const_mul]
  congr 1
  exact (integral_congr_ae (Filter.Eventually.of_forall hscaled)).trans (he.integral_comp' F)

end Langlands.NormalizedIntertwining.Archimedean
