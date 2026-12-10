import Langlands.Covering.KazhdanPatterson.KPComplexRankOneIwasawa
import Langlands.Covering.KazhdanPatterson.KPComplexSimpleFiber
import Langlands.Covering.KazhdanPatterson.KPComplexSimpleLineFamily
import Langlands.Representation.Archimedean.ComplexBlockRestriction

/-! # The complex simple-reflection integral in disk coordinates -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean Langlands.GeneralLinear MeasureTheory Metric Set
open ComplexSwapJacquet (chart chartTorus chartUnipotent ne_of_val_eq_succ)
open scoped ContDiff Manifold Matrix.Norms.Operator

private theorem block_swap {r : ℕ} (p : ℕ) (hp : p + 2 ≤ r) :
    ComplexBlock.block p hp (Matrix.GeneralLinearGroup.swap ℂ (0 : Fin 2) 1) =
      Matrix.GeneralLinearGroup.swap ℂ (ComplexBlock.pos p hp 0) (ComplexBlock.pos p hp 1) := by
  apply Units.ext
  rw [ComplexBlock.block_val]
  change ComplexBlock.blockMat p hp (Matrix.swap ℂ 0 1) =
    Matrix.swap ℂ (ComplexBlock.pos p hp 0) (ComplexBlock.pos p hp 1)
  ext a b
  rcases ComplexBlock.mem_range_or p hp a with ⟨k, rfl⟩ | ha
  · rcases ComplexBlock.mem_range_or p hp b with ⟨l, rfl⟩ | hb
    · rw [ComplexBlock.blockMat_apply_pos]
      fin_cases k <;> fin_cases l <;>
        simp [Matrix.swap, Equiv.Perm.permMatrix, ComplexBlock.pos_eq_pos_iff]
    · rw [ComplexBlock.blockMat_apply_right p hp _ _ hb]
      fin_cases k <;>
        simp [Matrix.swap, Equiv.Perm.permMatrix, (hb 0).symm, (hb 1).symm]
  · rw [ComplexBlock.blockMat_apply_left p hp _ ha]
    simp [Matrix.swap, Equiv.Perm.permMatrix, Matrix.one_apply, Equiv.swap_apply_def, ha 0, ha 1]

private theorem block_transvection {r : ℕ} (p : ℕ) (hp : p + 2 ≤ r) (x : ℂ) :
    ComplexBlock.block p hp (transvectionUnit (0 : Fin 2) 1 (by decide) x) =
      transvectionUnit (ComplexBlock.pos p hp 0) (ComplexBlock.pos p hp 1)
        ((ComplexBlock.pos_injective p hp).ne (by decide)) x := by
  apply Units.ext
  rw [ComplexBlock.block_val]
  change ComplexBlock.blockMat p hp (Matrix.transvection 0 1 x) =
    Matrix.transvection (ComplexBlock.pos p hp 0) (ComplexBlock.pos p hp 1) x
  simp only [Matrix.transvection, ComplexBlock.blockMat_add_lin, ComplexBlock.blockMat_one,
    ComplexBlock.lin_single]

private theorem chart_eq_polarBlock {r : ℕ} {i j : Fin r} (hj : (j : ℕ) = i + 1) (x : ℂ) :
    chart i j hj x =
      Iwasawa.diagonalUnits (chartTorus i j (complexPolarChartUnit x)) *
        (chartUnipotent i j hj x).val *
        ComplexBlock.block i.val (by omega)
          (complexDiskCompact (complexPolarRadius ‖x‖ • polarPhase 1 (Complex.arg x))) := by
  have hp : (i : ℕ) + 2 ≤ r := by omega
  have hi : ComplexBlock.pos i.val hp 0 = i := Fin.ext (by simp [ComplexBlock.pos_val])
  have hj' : ComplexBlock.pos i.val hp 1 = j := Fin.ext (by simpa [ComplexBlock.pos_val] using hj.symm)
  have hdiag (v : ℂˣ) :
      ComplexBlock.blockDiag i.val hp (chartTorus (0 : Fin 2) 1 v) = chartTorus i j v := by
    funext l
    simp [ComplexBlock.blockDiag, chartTorus, hi, hj']
  have hchart : chart i j hj x =
      Matrix.GeneralLinearGroup.swap ℂ i j * transvectionUnit i j (ne_of_val_eq_succ hj) x :=
    Units.ext rfl
  have hu : (chartUnipotent i j hj x).val = transvectionUnit i j (ne_of_val_eq_succ hj) (-x) :=
    Units.ext rfl
  rw [hchart, hu]
  have h := congrArg (ComplexBlock.block i.val hp) (kpComplexRankOneIwasawa x)
  simpa only [map_mul, block_swap, block_transvection, ComplexBlock.block_diagonalUnits,
    hdiag, hi, hj'] using h

private theorem norm_polarPhase_one (θ : ℝ) : ‖polarPhase 1 θ‖ = 1 := by
  simp [polarPhase, Complex.norm_exp, Complex.mul_re]

private theorem complexPolarArgument_norm_le_one (x : ℂ) :
    ‖complexPolarRadius ‖x‖ • polarPhase 1 (Complex.arg x)‖ ≤ 1 := by
  have hR : 1 ≤ Real.sqrt (1 + ‖x‖ ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg ‖x‖]
  have ht : 0 ≤ complexPolarRadius ‖x‖ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  rw [norm_smul, norm_polarPhase_one, mul_one, Real.norm_of_nonneg ht]
  exact inv_le_one_of_one_le₀ hR

private theorem principalSeriesCharacter_polarChart {r : ℕ} (k : Fin r → ℤ) (s : Fin r → ℂ)
    {i j : Fin r} (hj : (j : ℕ) = i + 1) (x : ℂ) :
    principalSeriesCharacter ℂ r (kpComplexCharacterFamily k s)
        (chartTorus i j (complexPolarChartUnit x)) =
      (-1 : ℂ) ^ (k i) * polarPhase (k j - k i) (Complex.arg x) *
        (complexPolarRadius ‖x‖ : ℂ) ^ (2 * (s i - s j) + 2) := by
  let R := Real.sqrt (1 + ‖x‖ ^ 2)
  let z := polarPhase 1 (Complex.arg x)
  let v := complexPolarChartUnit x
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hv : (v : ℂ) = (R : ℂ) * z := rfl
  have hn : ‖(v : ℂ)‖ = R := by
    rw [hv, norm_mul, norm_polarPhase_one, mul_one, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hdir : LocalFactor.ComplexTate.direction (v : ℂ) = z := by
    rw [LocalFactor.ComplexTate.direction, hn, hv]
    have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    field_simp [hR']
  have hphase : z ^ (k j - k i) = polarPhase (k j - k i) (Complex.arg x) := by
    simp only [z, polarPhase, Int.cast_one, one_mul, ← Complex.exp_int_mul]
    congr 1
    ring
  have hpow : (R : ℂ) ^ (2 * (s j - s i) - 2) =
      (complexPolarRadius ‖x‖ : ℂ) ^ (2 * (s i - s j) + 2) := by
    change _ = ((R⁻¹ : ℝ) : ℂ) ^ _
    rw [Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hR.le, ← Complex.cpow_neg]
    congr 1
    ring
  have huv : Units.mk0 (v : ℂ) v.ne_zero = v := Units.ext rfl
  change principalSeriesCharacter ℂ r (kpComplexCharacterFamily k s) (chartTorus i j v) = _
  rw [← huv, SimpleFiber.principalSeriesCharacter_chartTorus k s hj v.ne_zero, hdir, hphase, hn, hpow]

/-- Evaluate a section on the embedded disk matrix followed by right multiplication by `g`. -/
def complexPolarAmplitude {r : ℕ} (p : ℕ) (hp : p + 2 ≤ r) (f : GeneralLinear r ℂ → ℂ)
    (g : GeneralLinear r ℂ) (y : ℂ) : ℂ :=
  f (ComplexBlock.block p hp (complexDiskCompact y) * g)

theorem complexPolarAmplitude_regularity {r : ℕ} (p : ℕ) (hp : p + 2 ≤ r)
    {f : GeneralLinear r ℂ → ℂ} (hf : ContMDiff (matrixModel ℂ r) 𝓘(ℝ, ℂ) ∞ f)
    (g : GeneralLinear r ℂ) :
    Continuous (complexPolarAmplitude p hp f g) ∧
      ContDiffOn ℝ 2 (complexPolarAmplitude p hp f g) (closedBall 0 (1 / 2)) := by
  let M : ℂ → Matrix (Fin r) (Fin r) ℂ :=
    fun y => ComplexBlock.blockMat p hp (complexDiskMatrix y) * (g : Matrix (Fin r) (Fin r) ℂ)
  have hval (y : ℂ) : M y = (↑(ComplexBlock.block p hp (complexDiskCompact y) * g) :
      Matrix (Fin r) (Fin r) ℂ) := by
    rw [Units.val_mul, ComplexBlock.block_val, complexDiskCompact_val]
  have hu (y : ℂ) : IsUnit (M y) := by rw [hval]; exact Units.isUnit _
  have heq : complexPolarAmplitude p hp f g = fun y => unitsExtension f (M y) := by
    funext y
    rw [hval y, unitsExtension_val]
    rfl
  have hM : Continuous M :=
    ((ComplexBlock.contDiff_blockMat p hp).continuous.comp continuous_complexDiskMatrix).mul
      continuous_const
  have hM₂ : ContDiffOn ℝ 2 M (closedBall 0 (1 / 2)) :=
    (((ComplexBlock.contDiff_blockMat p hp).of_le (by norm_num)).comp_contDiffOn
      contDiffOn_complexDiskMatrix).mul contDiffOn_const
  rw [heq]
  refine ⟨continuousOn_univ.mp ?_, ?_⟩
  · exact (contDiffOn_unitsExtension hf).continuousOn.comp hM.continuousOn fun y _ => hu y
  · exact ((contDiffOn_unitsExtension hf).of_le (by norm_num)).comp hM₂ fun y _ => hu y

set_option maxHeartbeats 500000 in
/-- The pointwise polar kernel for a fixed principal-series section and any right argument. -/
theorem kpComplexSimplePolar_eval {r : ℕ} {k : Fin r → ℤ} {s : Fin r → ℂ}
    {f : GeneralLinear r ℂ → ℂ} (hf : f ∈ principalSeries ℂ r (kpComplexCharacterFamily k s))
    {i j : Fin r} (hj : (j : ℕ) = i + 1) (g : GeneralLinear r ℂ) (x : ℂ) :
    f (chart i j hj x * g) =
      (-1 : ℂ) ^ (k i) * complexPolarKernel (k j - k i)
        (complexPolarAmplitude i.val (by omega) f g) (s i - s j) x := by
  rw [chart_eq_polarBlock hj x, mul_assoc, hf.2, principalSeriesCharacter_polarChart k s hj x]
  unfold complexPolarKernel complexPolarAmplitude
  ring

private theorem flat_eval_polarKernel {r : ℕ} {k : Fin r → ℤ}
    {F : (Fin r → ℂ) → GeneralLinear r ℂ → ℂ} (hF : IsKPComplexFlatFamily k F)
    {i j : Fin r} (hj : (j : ℕ) = i + 1) (s : Fin r → ℂ)
    {g : GeneralLinear r ℂ} (hg : g ∈ unitaryCompact ℂ r) (x : ℂ) :
    F s (chart i j hj x * g) =
      (-1 : ℂ) ^ (k i) * complexPolarKernel (k j - k i)
        (complexPolarAmplitude i.val (by omega) (F 0) g) (s i - s j) x := by
  let y := complexPolarRadius ‖x‖ • polarPhase 1 (Complex.arg x)
  let κ : GeneralLinear r ℂ := ComplexBlock.block i.val (by omega) (complexDiskCompact y)
  have hκ : κ * g ∈ unitaryCompact ℂ r :=
    (unitaryCompact ℂ r).mul_mem
      (ComplexBlock.block_mem_unitaryCompact _ _
        (complexDiskCompact_mem_unitary (complexPolarArgument_norm_le_one x))) hg
  rw [kpComplexSimplePolar_eval (hF.1 s) hj g x]
  unfold complexPolarKernel complexPolarAmplitude
  rw [hF.2 s 0 _ hκ]

/-- For a flat family at a unitary argument, the simple-reflection integral is a
Mellin transform of a fixed compact-picture amplitude in the convergence half-plane. -/
def KPComplexSimplePolarStatement : Prop :=
  ∀ {r : ℕ} {k : Fin r → ℤ} {F : (Fin r → ℂ) → GeneralLinear r ℂ → ℂ},
    IsKPComplexFlatFamily k F →
    ∀ {i j : Fin r} (hj : (j : ℕ) = i + 1) (s : Fin r → ℂ) {g : GeneralLinear r ℂ},
      g ∈ unitaryCompact ℂ r → 0 < (s i - s j).re →
      kpComplexIntertwiningIntegral (Equiv.swap i j) (F s) g =
        (2 * (-1 : ℂ) ^ (k i)) *
          mellin ((Ioc 0 1).indicator (complexAngularAverage (k j - k i)
            (complexPolarAmplitude i.val (by omega) (F 0) g))) (2 * (s i - s j))

theorem kpComplexSimplePolar : KPComplexSimplePolarStatement := by
  intro r k F hF i j hj s g hg hs
  let A := complexPolarAmplitude i.val (by omega) (F 0) g
  have hA : Continuous A := (complexPolarAmplitude_regularity _ _ (hF.1 0).1 g).1
  have hM := (kpComplexPolarCoordinates (k j - k i) A hA.continuousOn (s i - s j) hs).2
  rw [SimpleLineFamily.intertwiningIntegral_swap_apply hj, mul_assoc, ← hM]
  congr 1
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (flat_eval_polarKernel hF hj s hg))

end Langlands.KazhdanPatterson
