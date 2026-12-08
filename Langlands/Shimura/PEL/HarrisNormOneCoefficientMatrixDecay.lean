import Langlands.Shimura.PEL.HarrisNormOneCoefficientPositiveDecay
import Langlands.Shimura.PEL.HarrisPacketRankTwoChart
import Langlands.Shimura.PEL.HarrisNormOneWittConstantTerm
import Langlands.Shimura.PEL.HarrisNormOneWittRadialBound

/-! # Matrix power decay and radical majorants for Harris coefficients -/

noncomputable section

open NumberField Matrix MeasureTheory Set
open Langlands.Algebra.RankOneMatrix
open Langlands.Archimedean Langlands.FiniteVectors
open scoped Classical InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

private theorem sum_norm_entries_mul_le {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    (∑ i, ∑ j, ‖(A * B) i j‖) ≤ (∑ i, ∑ j, ‖A i j‖) * (∑ i, ∑ j, ‖B i j‖) := by
  rw [Finset.sum_mul, Finset.sum_comm (f := fun i j => ‖B i j‖)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun l _ => norm_nonneg (B l j))
    (Finset.mem_univ k)) (norm_nonneg _)

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)

local notation "n" => (r + 2 : ℕ)
local notation "ρ" => ((r + 1 : ℕ) : ℝ)
local notation "b" => Fin.last (r + 1)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ
local notation "G₊" => normOneUnitary σ
local notation "d" => C.distinguished
local notation "J" => signatureMatrix n (r + 1)
local notation "mat" => (fun g : G₁ => pointMatrices D C g.val d)

/-- Submultiplicative size from the matrix at the distinguished place. -/
def harrisNormOneMatrixSize (g : G₁) : ℝ :=
  max 1 (∑ i, ∑ j, ‖mat g i j‖)

local notation "size" => harrisNormOneMatrixSize D C

theorem one_le_harrisNormOneMatrixSize (g : G₁) : 1 ≤ size g := le_max_left _ _

theorem norm_last_le_harrisNormOneMatrixSize (g : G₁) : ‖mat g b b‖ ≤ size g := by
  refine (Finset.single_le_sum (f := fun j => ‖mat g b j‖)
    (fun j _ => norm_nonneg _) (Finset.mem_univ b)).trans ?_
  exact (Finset.single_le_sum (f := fun i => ∑ j, ‖mat g i j‖)
    (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ b)).trans
      (le_max_right _ _)

theorem harrisNormOneMatrixSize_mul_le (g h : G₁) : size (g * h) ≤ size g * size h := by
  unfold harrisNormOneMatrixSize
  apply max_le
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · change (∑ i, ∑ j, ‖pointMatrices D C (g.val * h.val) d i j‖) ≤ _
    rw [pointMatrices_mul_apply]
    exact (sum_norm_entries_mul_le (mat g) (mat h)).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity))

theorem continuous_harrisNormOneMatrixSize : Continuous size := by
  let : Module.Finite ℚ A := D.finite_rat
  have hm : Continuous mat :=
    (continuous_apply d).comp ((continuous_pointMatrices D C).comp continuous_subtype_val)
  exact continuous_const.max (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => ((continuous_apply j).comp ((continuous_apply i).comp hm)).norm)

theorem harrisNormOneMatrixSize_translate_rpow_le (l g q : G₁) {p : ℝ} (hp : 0 ≤ p) :
    size (l * g * q) ^ (-p) ≤ (size l⁻¹ * size q⁻¹) ^ p * size g ^ (-p) := by
  have hpos (v : G₁) : 0 < size v := zero_lt_one.trans_le (one_le_harrisNormOneMatrixSize D C v)
  have hbase : size g ≤ (size l⁻¹ * size q⁻¹) * size (l * g * q) := calc
    _ = size (l⁻¹ * (l * g * q) * q⁻¹) := by simp [mul_assoc]
    _ ≤ size (l⁻¹ * (l * g * q)) * size q⁻¹ := harrisNormOneMatrixSize_mul_le D C _ _
    _ ≤ (size l⁻¹ * size (l * g * q)) * size q⁻¹ :=
      mul_le_mul_of_nonneg_right (harrisNormOneMatrixSize_mul_le D C _ _) (hpos _).le
    _ = _ := by ring
  have hs : 0 < size l⁻¹ * size q⁻¹ := mul_pos (hpos _) (hpos _)
  have h := Real.rpow_le_rpow_of_nonpos (hpos g) hbase (neg_nonpos.mpr hp)
  rw [Real.mul_rpow hs.le (hpos _).le, Real.rpow_neg hs.le, ← div_eq_inv_mul] at h
  rw [mul_comm]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hs p)).mp h

private theorem sum_norm_sq_column (U : Mat) (hU : Uᴴ * J * U = J) (j : Fin n) :
    (∑ i ∈ Finset.univ.erase b, ‖U i j‖ ^ 2) = (if j = b then -1 else 1) + ‖U b j‖ ^ 2 := by
  have hj := congrArg (fun T : Mat => T j j) hU
  change (Uᴴ * J * U) j j = J j j at hj
  rw [Matrix.mul_apply] at hj
  simp only [← signatureAt_last_eq_harrisSignature r, signatureAt,
    Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq] at hj
  change (∑ i, star (U i j) * (if i = b then -1 else 1) * U i j) =
    (if j = b then -1 else 1) at hj
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b)] at hj
  have hsum : (∑ i ∈ Finset.univ.erase b, star (U i j) * (if i = b then -1 else 1) * U i j) =
      ((∑ i ∈ Finset.univ.erase b, ‖U i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ite_eq_right (Finset.mem_erase.mp hi).1, mul_one, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  rw [hsum] at hj
  have hr := congrArg Complex.re hj
  by_cases hjb : j = b <;>
    simp [hjb, Complex.mul_re, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq] at hr ⊢ <;>
    linarith

private theorem norm_entry_le_twice_norm_last (U : Matˣ) (hU : (U : Mat)ᴴ * J * (U : Mat) = J)
    (i j : Fin n) : ‖(U : Mat) i j‖ ≤ 2 * ‖(U : Mat) b b‖ := by
  let T : Mat := U
  have hInv : ((U⁻¹ : Matˣ) : Mat) = J * Tᴴ * J := by
    have h := congrArg (fun Z : Mat => J * Z) hU
    have h' : (J * Tᴴ * J) * T = 1 := by
      simpa only [mul_assoc, signatureMatrix_sq] using h
    exact Units.inv_eq_of_mul_eq_one_left h'
  have hRow : T * J * Tᴴ = J := by
    have h := congrArg (fun Z : Mat => Z * J) (Units.mul_inv U)
    change (T * ((U⁻¹ : Matˣ) : Mat)) * J = 1 * J at h
    rw [hInv, one_mul] at h
    simpa only [mul_assoc, signatureMatrix_sq, mul_one] using h
  have hCol := sum_norm_sq_column T hU j
  have hLast := sum_norm_sq_column Tᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact hRow) b
  simp only [ite_true, Matrix.conjTranspose_apply, norm_star] at hLast
  have hrow (k : Fin n) : ‖T b k‖ ^ 2 ≤ ‖T b b‖ ^ 2 := by
    by_cases hkb : k = b
    · rw [hkb]
    have h := Finset.single_le_sum (f := fun l => ‖T b l‖ ^ 2) (fun l _ => sq_nonneg _)
      (Finset.mem_erase.mpr ⟨hkb, Finset.mem_univ _⟩)
    linarith
  have hs : 1 ≤ ‖T b b‖ ^ 2 := by
    linarith [Finset.sum_nonneg (s := Finset.univ.erase b) (f := fun l => ‖T b l‖ ^ 2)
      (fun l _ => sq_nonneg _)]
  have he : ‖T i j‖ ^ 2 ≤ (2 * ‖T b b‖) ^ 2 := by
    by_cases hib : i = b
    · rw [hib, mul_pow]
      linarith [hrow j, sq_nonneg ‖T b b‖]
    have h := Finset.single_le_sum (f := fun l => ‖T l j‖ ^ 2) (fun l _ => sq_nonneg _)
      (Finset.mem_erase.mpr ⟨hib, Finset.mem_univ _⟩)
    rw [mul_pow]
    by_cases hjb : j = b
    · subst j
      simp only [ite_true] at hCol
      linarith
    · simp only [hjb, ite_false] at hCol
      linarith [hrow j]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp he

private theorem size_le_last (g : G₊) : size g.val ≤ (2 * (n : ℝ) ^ 2) * ‖mat g.val b b‖ := by
  let U : Matˣ := Units.map (Pi.evalMonoidHom (fun _ : E →+* ℝ => Mat) d)
    (C.realSimilitudesEquiv D.totallyRealBasis g.val.val).val.1
  have hU : (U : Mat)ᴴ * J * (U : Mat) = J := by
    change (mat g.val)ᴴ * J * mat g.val = _
    have hg : multiplier σ g.val.val = 1 := g.property
    simpa [hg] using conjTranspose_pointMatrices_distinguished D C g.val.val
  have hentry (i j : Fin n) : ‖mat g.val i j‖ ≤ 2 * ‖mat g.val b b‖ :=
    norm_entry_le_twice_norm_last U hU i j
  unfold harrisNormOneMatrixSize
  apply max_le
  · have hs := one_le_norm_distinguished_last D C g
    have hn : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    nlinarith
  · calc
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, 2 * ‖mat g.val b b‖ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
      _ = _ := by simp; ring

section Coefficients

variable (P : RealRepresentation.{u,v,w,h} D C)
local notation "FPart" => P.finitePart.toSubmodule

variable {χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ}

set_option maxHeartbeats 1000000 in
private theorem exists_matrix_power_bound_on_unitary
    (hχ : HasCentralCharacter σ P.linearAction χ)
    (μ : Measure G₁) [μ.IsHaarMeasure] (hP : P.IsDiscreteSeries μ) (x y : FPart) :
    ∃ p > ρ, ∃ M ≥ (0 : ℝ), ∀ g : normOneUnitary σ,
      ‖⟪x.val, P.action g.val.val y.val⟫_ℂ‖ ≤ M * size g.val ^ (-p) := by
  let d₀ := C.distinguished
  let re := Finite.equivFin (E →+* ℝ)
  let e := (D.harrisNormOneGroupChart C).trans (harrisUnitaryReindex re d₀)
  obtain ⟨ε, hε, M, hM, hdec⟩ := exists_exp_decay_harrisUnitaryChartAction D C P re hχ μ hP x y
  let p := ρ + ε
  let K := 2 * (n : ℝ) ^ 2
  have hp : ρ < p := by dsimp [p]; linarith
  have hK : 0 < K := by positivity
  refine ⟨p, hp, M * K ^ p, by positivity, fun g => ?_⟩
  let g' := e g
  let t := harrisBallRadius (harrisUnitaryBallOrbit g')
  let s := ‖pointMatrices D C g.val.val d₀ b b‖
  have hmat : harrisUnitaryComponent (re d₀) g' = pointMatrices D C g.val.val d₀ := by
    change (D.harrisNormOneGroupChart C g).val.val (re.symm (re d₀)) = _
    rw [Equiv.symm_apply_apply]
    exact congrArg (fun z => z.val.1.val d₀) (unitaryInclusion_harrisNormOneUnitaryEquiv D C g)
  have hJ : star (harrisUnitaryComponent (re d₀) g') * J *
      harrisUnitaryComponent (re d₀) g' = J := by
    rw [hmat]
    change (pointMatrices D C g.val.val d₀)ᴴ * J * pointMatrices D C g.val.val d₀ = _
    have hg : multiplier σ g.val.val = 1 := g.property
    simpa [hg] using conjTranspose_pointMatrices_distinguished D C g.val.val
  have hs : Real.cosh t = s := by
    have h := cosh_harrisBallRadius_orbit g' hJ
    rw [hmat] at h
    exact h
  have ht : 0 ≤ t := Real.artanh_nonneg (Real.sqrt_nonneg _)
  have hse : s ≤ Real.exp t := by
    rw [← hs, Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (by linarith : -t ≤ t)]
  have hg := hdec g'
  change ‖⟪x.val, P.action (e.symm (e g)).val.val y.val⟫_ℂ‖ ≤ M * Real.exp (-p * t) at hg
  rw [ContinuousMulEquiv.symm_apply_apply] at hg
  have hsize := (size_le_last D C g).trans (mul_le_mul_of_nonneg_left hse hK.le)
  have h := Real.rpow_le_rpow_of_nonpos
    (zero_lt_one.trans_le (one_le_harrisNormOneMatrixSize D C g.val)) hsize
    (neg_nonpos.mpr ((Nat.cast_nonneg _).trans hp.le))
  rw [Real.mul_rpow hK.le (Real.exp_pos _).le, Real.rpow_neg hK.le, ← Real.exp_mul] at h
  have hpow : Real.exp (-p * t) ≤ K ^ p * size g.val ^ (-p) := by
    rw [← div_eq_inv_mul, mul_comm t] at h
    simpa only [mul_comm (size g.val ^ (-p))] using (div_le_iff₀ (Real.rpow_pos_of_pos hK _)).mp h
  simpa only [mul_assoc] using hg.trans (mul_le_mul_of_nonneg_left hpow hM)

set_option maxHeartbeats 1000000 in
/-- Power decay for all norm-one components, with exponent strictly greater
than the radial normalizing exponent `r + 1`. -/
theorem exists_harrisNormOneCoefficientMatrixPowerDecay
    (hχ : HasCentralCharacter σ P.linearAction χ)
    (μ : Measure G₁) [μ.IsHaarMeasure] (hP : P.IsDiscreteSeries μ) (x y : FPart) :
    ∃ p > ρ, ∃ M ≥ (0 : ℝ), ∀ g : G₁,
      ‖⟪x.val, P.action g.val y.val⟫_ℂ‖ ≤ M * size g ^ (-p) := by
  obtain ⟨p₀, hp₀, M₀, hM₀, hpos⟩ := exists_matrix_power_bound_on_unitary D C P hχ μ hP x y
  by_cases h : 3 ≤ n ∨ ∃ i : E →+* ℝ, i ≠ C.distinguished
  · refine ⟨p₀, hp₀, M₀, hM₀, fun g => hpos ⟨g, ?_⟩⟩
    have hg : 0 < (normOneMultiplier σ g : ℝ) := D.realMultiplier_positive C h g.val
    exact Units.val_eq_one.mp ((normOneMultiplier_eq_one_or_neg_one σ g).resolve_right (by linarith))
  have hr : r = 0 := by have := (not_or.mp h).1; omega
  have hone (i : E →+* ℝ) : i = C.distinguished := by
    by_contra hi
    exact (not_or.mp h).2 ⟨i, hi⟩
  subst r
  let σ₂ := D.rationalInvolution
  let G₂ := normOne σ₂
  let size₂ := harrisNormOneMatrixSize D C
  let s : G₂ := ⟨HarrisRankTwo.swapPoint D C hone, by
    change (multiplier σ₂ (HarrisRankTwo.swapPoint D C hone)) ^ 2 = 1
    rw [HarrisRankTwo.swapPoint_multiplier]
    simp⟩
  have hs : s⁻¹ = s := Subtype.ext (HarrisRankTwo.swapPoint_inv D C hone)
  have hss₁ : s * s = 1 := (congrArg (fun z : G₂ => s * z) hs.symm).trans (mul_inv_cancel _)
  have hsν : (normOneMultiplier σ₂ s : ℝ) = -1 := by
    change (multiplier σ₂ (HarrisRankTwo.swapPoint D C hone) : ℝ) = _
    rw [HarrisRankTwo.swapPoint_multiplier]
    rfl
  let R := normCompactRepresentation (D.archimedeanCentralizer C) P.action
  let W := (orbitSpan R x.val).map (P.action s.val).toLinearMap
  let : FiniteDimensional ℂ (orbitSpan R x.val) := x.property
  have hx' : P.action s.val x.val ∈ P.finitePart.toSubmodule := by
    change FiniteDimensional ℂ (orbitSpan R (P.action s.val x.val))
    apply Submodule.finiteDimensional_of_le (S₂ := W)
    apply Submodule.span_le.mpr
    rintro z ⟨k, rfl⟩
    let k' : D.archimedeanCentralizer C :=
      ⟨s.val * k.val * s.val, HarrisRankTwo.swap_conjugate_mem D C hone k⟩
    refine ⟨R k' x.val, action_mem_orbitSpan R k' x.val, ?_⟩
    change P.action s.val (P.action k'.val x.val) = P.action k.val (P.action s.val x.val)
    have hss : s.val * s.val = 1 := congrArg Subtype.val hss₁
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp,
      ← map_mul, ← map_mul]
    change P.action (s.val * (s.val * k.val * s.val)) x.val = _
    congr 2
    rw [← mul_assoc, ← mul_assoc, hss, one_mul]
  let x' : P.finitePart.toSubmodule := ⟨P.action s.val x.val, hx'⟩
  obtain ⟨p₁, hp₁, M₁, hM₁, htrans⟩ :=
    exists_matrix_power_bound_on_unitary D C P hχ μ hP x' y
  let p := min p₀ p₁
  let K := size₂ s ^ p
  have hK : 0 ≤ K := Real.rpow_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans
    (one_le_harrisNormOneMatrixSize D C s)) _
  refine ⟨p, lt_min hp₀ hp₁, M₀ + M₁ * K, by positivity, fun g => ?_⟩
  have hsize (u : G₂) := one_le_harrisNormOneMatrixSize D C u
  have hpower (u : G₂) {q : ℝ} (hq : p ≤ q) :
      size₂ u ^ (-q) ≤ size₂ u ^ (-p) :=
    Real.rpow_le_rpow_of_exponent_le (hsize u) (neg_le_neg hq)
  by_cases hg : g ∈ normOneUnitary σ₂
  · refine (hpos ⟨g, hg⟩).trans ((mul_le_mul_of_nonneg_left (hpower g (min_le_left _ _)) hM₀).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hM₁ hK))
      (Real.rpow_nonneg (zero_le_one.trans (hsize g)) _)
  have hgν : (normOneMultiplier σ₂ g : ℝ) = -1 :=
    (normOneMultiplier_eq_one_or_neg_one σ₂ g).resolve_left (fun h => hg (Units.val_eq_one.mp h))
  have hu : s * g ∈ normOneUnitary σ₂ := by
    change normOneMultiplier σ₂ (s * g) = 1
    apply Units.val_eq_one.mp
    rw [map_mul, Units.val_mul, hsν, hgν]
    norm_num
  have he : ⟪x'.val, P.action (s * g).val y.val⟫_ℂ = ⟪x.val, P.action g.val y.val⟫_ℂ := by
    simpa [x', Subgroup.coe_mul, map_mul, mul_apply_eq_comp] using
      hP.1 s x.val (P.action g.val y.val)
  have hsg : s * (s * g) = g := by
    rw [← mul_assoc, hss₁, one_mul]
  have hmul := harrisNormOneMatrixSize_mul_le D C s (s * g)
  rw [hsg] at hmul
  have hpow : size₂ (s * g) ^ (-p) ≤ K * size₂ g ^ (-p) := by
    have h := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (hsize g)) hmul
      (neg_nonpos.mpr ((Nat.cast_nonneg _).trans (lt_min hp₀ hp₁).le))
    rw [Real.mul_rpow (zero_le_one.trans (hsize s)) (zero_le_one.trans (hsize (s * g))),
      Real.rpow_neg (zero_le_one.trans (hsize s))] at h
    rw [← div_eq_inv_mul] at h
    change size₂ (s * g) ^ (-p) ≤ size₂ s ^ p * size₂ g ^ (-p)
    rw [mul_comm (size₂ s ^ p)]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hsize s)) _)).mp h
  rw [← he]
  calc
    _ ≤ M₁ * size₂ (s * g) ^ (-p₁) := htrans ⟨s * g, hu⟩
    _ ≤ M₁ * (K * size₂ g ^ (-p)) :=
      mul_le_mul_of_nonneg_left ((hpower (s * g) (min_le_right _ _)).trans hpow) hM₁
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM₀)
        (Real.rpow_nonneg (zero_le_one.trans (hsize g)) _)

end Coefficients

local notation "N" => (harrisRealParabolicProjection D C).ker
local notation "NInc" => harrisNormOneWittUnipotentInclusion D C
local notation "S" => harrisNormOneWittSplit D C
local notation "μN" => harrisRealUnipotentHaar D C

private local instance : MeasurableSpace N := borel _
private local instance : BorelSpace N := ⟨rfl⟩

/-- Uniform compact-translate majorants are available for functions with
power decay above the radical dimension threshold. -/
theorem radicalMajorants_of_matrixPowerDecay (f : G₁ → ℂ) {p L₀ : ℝ} (hp : ρ < p) (hL₀ : 0 ≤ L₀)
    (hdec : ∀ g : G₁, ‖f g‖ ≤ L₀ * size g ^ (-p)) :
    HasHarrisNormOneWittRadicalMajorants D C f := by
  let : Module.Finite ℚ A := D.finite_rat
  have hp₀ : 0 ≤ p := (Nat.cast_nonneg _).trans hp.le
  have hs : S 0 = 1 := by
    change harrisNormOneWittLeviInclusion D C 1 = 1
    exact map_one _
  obtain ⟨L, _, hnorm⟩ := exists_normalized_integral_radical_last_pow_bound D C hp
  have hI := (hnorm 0).1
  simp only [hs, mul_one] at hI
  have hpos (u₀ : N) : 0 < ‖mat (NInc u₀) b b‖ := by
    exact zero_lt_one.trans_le
      (one_le_norm_distinguished_last D C ⟨NInc u₀, harrisNormOneWittUnipotentInclusion_mem_unitary D C u₀⟩)
  have hI' : Integrable (fun u₀ : N => size (NInc u₀) ^ (-p)) μN := by
    have hs' := (continuous_harrisNormOneMatrixSize D C).comp
      (isClosedEmbedding_harrisNormOneWittUnipotentInclusion D C).continuous
    have hs'' : Continuous fun u₀ : N => size (NInc u₀) ^ (-p) :=
      hs'.rpow_const (fun u₀ => Or.inl
        (zero_lt_one.trans_le (one_le_harrisNormOneMatrixSize D C (NInc u₀))).ne')
    refine hI.mono' hs''.aestronglyMeasurable (Filter.Eventually.of_forall fun u₀ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg
      (zero_le_one.trans (one_le_harrisNormOneMatrixSize D C (NInc u₀))) _)]
    exact Real.rpow_le_rpow_of_nonpos (hpos u₀) (norm_last_le_harrisNormOneMatrixSize D C _) (neg_nonpos.mpr hp₀)
  intro L R hL hR
  have hc : Continuous fun g : G₁ => size g⁻¹ := (continuous_harrisNormOneMatrixSize D C).comp continuous_inv
  obtain ⟨K₁, hK₁⟩ := hL.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨K₂, hK₂⟩ := hR.exists_bound_of_continuousOn hc.continuousOn
  let K := max 1 K₁ * max 1 K₂
  have hK : 0 ≤ K := by positivity
  refine ⟨fun u₀ => (L₀ * K ^ p) * size (NInc u₀) ^ (-p), hI'.const_mul _, fun l hl q hq u₀ => ?_⟩
  have h₁ : size l⁻¹ ≤ max 1 K₁ := (le_abs_self _).trans ((hK₁ l hl).trans (le_max_right _ _))
  have h₂ : size q⁻¹ ≤ max 1 K₂ := (le_abs_self _).trans ((hK₂ q hq).trans (le_max_right _ _))
  refine (hdec (l * NInc u₀ * q)).trans ((mul_le_mul_of_nonneg_left
    (harrisNormOneMatrixSize_translate_rpow_le D C l (NInc u₀) q hp₀) hL₀).trans ?_)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hL₀)
    (Real.rpow_nonneg (zero_le_one.trans (one_le_harrisNormOneMatrixSize D C _)) _)
  have hnonneg (g : G₁) : 0 ≤ size g := zero_le_one.trans (one_le_harrisNormOneMatrixSize D C g)
  exact Real.rpow_le_rpow (mul_nonneg (hnonneg _) (hnonneg _))
    (mul_le_mul h₁ h₂ (hnonneg _) (by positivity)) hp₀

/-- A fixed signed right translate retains the two-sided normalized
radical-integral bound. -/
theorem exists_normalized_radicalIntegral_bound_of_matrixPowerDecay (f : G₁ → ℂ) (hf : Continuous f)
    {p L₀ : ℝ} (hp : ρ < p) (hL₀ : 0 ≤ L₀) (hdec : ∀ g : G₁, ‖f g‖ ≤ L₀ * size g ^ (-p)) (q : G₁) :
    ∃ L ≥ (0 : ℝ), ∀ t,
      Integrable (fun u₀ : N => f (NInc u₀ * S t * q)) μN ∧
      ‖(Real.exp (-ρ * t) : ℂ) * (∫ u₀ : N, f (NInc u₀ * S t * q) ∂μN)‖ ≤
        L * Real.exp (-(p - ρ) * |t|) := by
  let : Module.Finite ℚ A := D.finite_rat
  have hp₀ : 0 ≤ p := (Nat.cast_nonneg _).trans hp.le
  obtain ⟨M, hM, hrad⟩ := exists_normalized_integral_radical_last_pow_bound D C hp
  let K := L₀ * (size 1 * size q⁻¹) ^ p
  have hnonneg (g : G₁) : 0 ≤ size g := zero_le_one.trans (one_le_harrisNormOneMatrixSize D C g)
  have hK : 0 ≤ K := mul_nonneg hL₀ (Real.rpow_nonneg (mul_nonneg (hnonneg _) (hnonneg _)) _)
  refine ⟨K * M, mul_nonneg hK hM, fun t => ?_⟩
  let bₜ (u₀ : N) := f (NInc u₀ * S t * q)
  let Wₜ (u₀ : N) := ‖mat (NInc u₀ * S t) b b‖ ^ (-p)
  have hW : Integrable Wₜ μN := (hrad t).1
  have hgₜ : Continuous fun u₀ : N => NInc u₀ * S t :=
    (isClosedEmbedding_harrisNormOneWittUnipotentInclusion D C).continuous.mul continuous_const
  have hc : Continuous bₜ := hf.comp (hgₜ.mul continuous_const)
  have hle (u₀ : N) : ‖bₜ u₀‖ ≤ K * Wₜ u₀ := by
    let g := NInc u₀ * S t
    have hg : g ∈ G₊ := (normOneUnitary σ).mul_mem
      (harrisNormOneWittUnipotentInclusion_mem_unitary D C u₀) (harrisNormOneWittSplit_mem_unitary D C t)
    have hx : 0 < ‖mat g b b‖ := zero_lt_one.trans_le (one_le_norm_distinguished_last D C ⟨g, hg⟩)
    have h := harrisNormOneMatrixSize_translate_rpow_le D C 1 g q hp₀
    simp only [inv_one, one_mul] at h
    have hW' := Real.rpow_le_rpow_of_nonpos hx (norm_last_le_harrisNormOneMatrixSize D C g)
      (neg_nonpos.mpr hp₀)
    calc
      _ ≤ L₀ * size (g * q) ^ (-p) := hdec _
      _ ≤ K * size g ^ (-p) := by
        simpa only [K, mul_assoc] using mul_le_mul_of_nonneg_left h hL₀
      _ ≤ _ := mul_le_mul_of_nonneg_left hW' hK
  have hi := (hW.const_mul K).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall hle)
  refine ⟨hi, ?_⟩
  have hbound := (norm_integral_le_integral_norm bₜ).trans
    (integral_mono hi.norm (hW.const_mul K) hle)
  rw [integral_const_mul] at hbound
  change ‖(Real.exp (-ρ * t) : ℂ) * ∫ u₀, bₜ u₀ ∂μN‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc
    _ ≤ Real.exp (-ρ * t) * (K * ∫ u₀, Wₜ u₀ ∂μN) :=
      mul_le_mul_of_nonneg_left hbound (Real.exp_nonneg _)
    _ = K * (Real.exp (-ρ * t) * ∫ u₀, Wₜ u₀ ∂μN) := by ring
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hrad t).2 hK

end Langlands.Shimura.KottwitzReal
