import Langlands.Covering.KazhdanPatterson.KPComplexSimpleContinuation
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetOpenCellBridge
import Langlands.Representation.Archimedean.ComplexStrictSwapCovariance
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesCompactWords

/-!
# Integrability of the integrand of the continuation

See the Markdown page of this module.
-/

noncomputable section

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Complex Filter Topology
open scoped ComplexConjugate Manifold ContDiff Matrix.Norms.Operator ENNReal

namespace Langlands.KazhdanPatterson.SimpleIntegrability

open Langlands.GeneralLinear
open Langlands.Archimedean
open Langlands.KazhdanPatterson.SimpleStages
open Langlands.KazhdanPatterson.SimpleContinuation
open Langlands.LocalFactor.Archimedean (complexStandardMeasure)
open Langlands.Archimedean.ComplexSwapJacquet (chart ne_of_val_eq_succ lt_of_val_eq_succ
  chartUnipotent swap_mul_mul_swap_apply swap_le_or contDiff_transvection)
open Langlands.Global.RankinSelbergGlobal.ComplexJacquetChamberConvergence (sphericalMajorant
  sphericalMajorant_mem radialChar)

variable {r : ℕ} {i j : Fin r}

/-! ## The chart and the Iwasawa decomposition -/

/-- The root element `1 + z E_ij`. -/
abbrev rootElement (hj : (j : ℕ) = i + 1) (z : ℂ) : Langlands.GeneralLinear r ℂ :=
  Matrix.GeneralLinearGroup.transvection i j (ne_of_val_eq_succ hj) z

theorem rootElement_mem (hj : (j : ℕ) = i + 1) (z : ℂ) :
    rootElement hj z ∈ upperUnipotent r ℂ := by
  have h := (chartUnipotent i j hj (-z)).2
  simpa only [chartUnipotent, neg_neg] using h

theorem rootElement_mul_neg (hj : (j : ℕ) = i + 1) (z : ℂ) :
    rootElement hj (-z) * rootElement hj z = 1 := by
  apply Units.ext
  change Matrix.transvection i j (-z) * Matrix.transvection i j z = 1
  rw [Matrix.transvection_mul_transvection_same i j (ne_of_val_eq_succ hj)]
  simp

/-- `s x(z) u = v s x(z + u_ij)` with `v` upper unipotent. -/
theorem chart_mul_unipotent (hj : (j : ℕ) = i + 1) (u : upperUnipotent r ℂ) (z : ℂ) :
    ∃ v : upperUnipotent r ℂ,
      chart i j hj z * (u : Langlands.GeneralLinear r ℂ) =
        (v : Langlands.GeneralLinear r ℂ) * chart i j hj (z + u.val i j) := by
  let s : Langlands.GeneralLinear r ℂ := Matrix.GeneralLinearGroup.swap ℂ i j
  let t : ℂ := u.val i j
  let m := rootElement hj z * u.val * rootElement hj (-(z + t))
  have hm : m ∈ upperUnipotent r ℂ :=
    mul_mem (mul_mem (rootElement_mem hj z) u.2) (rootElement_mem hj (-(z + t)))
  have hmij : m i j = 0 := by
    change (Matrix.transvection i j z * u.val.val *
      Matrix.transvection i j (-(z + t))) i j = 0
    have huji : u.val j i = 0 := u.2.1 (lt_of_val_eq_succ hj)
    rw [Matrix.mul_transvection_apply_same, Matrix.transvection_mul_apply_same,
      Matrix.transvection_mul_apply_same, u.2.2 j, u.2.2 i, huji]
    change t + z * 1 + -(z + t) * (1 + z * 0) = 0
    ring
  have hconj : s * m * s ∈ upperUnipotent r ℂ := by
    rw [mem_upperUnipotent_iff]
    refine ⟨fun a b hab => ?_, fun a => ?_⟩
    · change (Matrix.swap ℂ i j * m.val * Matrix.swap ℂ i j) a b = 0
      rw [swap_mul_mul_swap_apply]
      rcases swap_le_or hj hab.le with h | ⟨ha, hb⟩
      · exact hm.1 (lt_of_le_of_ne h fun he => hab.ne ((Equiv.swap i j).injective he))
      · rw [ha, hb]
        exact hmij
    · change (Matrix.swap ℂ i j * m.val * Matrix.swap ℂ i j) a a = 1
      rw [swap_mul_mul_swap_apply]
      exact hm.2 _
  have hsq : s * s = 1 := Units.ext (Matrix.swap_mul_self i j)
  refine ⟨⟨s * m * s, hconj⟩, ?_⟩
  change s * rootElement hj z * u.val =
    s * m * s * (s * rootElement hj (z + t))
  calc
    _ = s * (m * rootElement hj (z + t)) := by
      dsimp only [m]
      rw [mul_assoc (rootElement hj z * u.val), rootElement_mul_neg, mul_one, ← mul_assoc]
    _ = _ := by
      symm
      calc
        _ = (s * m) * (s * (s * rootElement hj (z + t))) := by rw [mul_assoc (s * m)]
        _ = (s * m) * rootElement hj (z + t) := by rw [← mul_assoc s s, hsq, one_mul]
        _ = _ := mul_assoc _ _ _

theorem rootElement_mul_diagonal (hj : (j : ℕ) = i + 1) (a : Fin r → ℂˣ) (z : ℂ) :
    rootElement hj z * Iwasawa.diagonalUnits a =
      Iwasawa.diagonalUnits a * rootElement hj (((a j : ℂ) / (a i : ℂ)) * z) := by
  apply Units.ext
  change Matrix.transvection i j z * Matrix.diagonal (fun k => (a k : ℂ)) =
    Matrix.diagonal (fun k => (a k : ℂ)) *
      Matrix.transvection i j (((a j : ℂ) / (a i : ℂ)) * z)
  ext p q
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transvection, Matrix.add_apply]
  by_cases hpq : p = q
  · subst q
    have h : ¬(i = p ∧ j = p) := fun h => ne_of_val_eq_succ hj (h.1.trans h.2.symm)
    simp [h]
  · by_cases h : i = p ∧ j = q
    · obtain ⟨rfl, rfl⟩ := h
      simp only [Matrix.one_apply_ne hpq, Matrix.single_apply_same, zero_add]
      field_simp [(a i).ne_zero]
    · simp [Matrix.one_apply_ne hpq, h]

/-- `s x(z) diag(a) = diag(a ∘ τ) s x((aⱼ/aᵢ) z)`. -/
theorem chart_mul_diagonal (hj : (j : ℕ) = i + 1) (a : Fin r → ℂˣ) (z : ℂ) :
    chart i j hj z * Iwasawa.diagonalUnits a =
      Iwasawa.diagonalUnits (fun k => a (Equiv.swap i j k)) *
        chart i j hj (((a j : ℂ) / (a i : ℂ)) * z) := by
  let s : Langlands.GeneralLinear r ℂ := permutation r ℂ (Equiv.swap i j)
  have hinv : (Equiv.swap i j)⁻¹ = Equiv.swap i j := Equiv.symm_swap i j
  have hs : s = Matrix.GeneralLinearGroup.swap ℂ i j := by
    apply Units.ext
    rw [permutation_coe, hinv]
    rfl
  have h : s * Iwasawa.diagonalUnits a =
      Iwasawa.diagonalUnits (fun k => a (Equiv.swap i j k)) * s := by
    simpa only [hinv] using permutation_mul_diagonalUnits r (Equiv.swap i j) a
  change Matrix.GeneralLinearGroup.swap ℂ i j * rootElement hj z * Iwasawa.diagonalUnits a =
    Iwasawa.diagonalUnits (fun k => a (Equiv.swap i j k)) *
      (Matrix.GeneralLinearGroup.swap ℂ i j * rootElement hj (((a j : ℂ) / (a i : ℂ)) * z))
  rw [← hs, mul_assoc, rootElement_mul_diagonal, ← mul_assoc, h, mul_assoc]

/-- `s x(y) diag(a) u x = diag(a ∘ τ) v s x((aⱼ/aᵢ) y + u_ij) x` with `v` upper unipotent. -/
theorem chart_mul_iwasawa (hj : (j : ℕ) = i + 1) (a : Fin r → ℂˣ) (u : upperUnipotent r ℂ)
    (x : Langlands.GeneralLinear r ℂ) (y : ℂ) :
    ∃ v : upperUnipotent r ℂ,
      chart i j hj y * (Iwasawa.diagonalUnits a * (u : Langlands.GeneralLinear r ℂ) * x) =
        Iwasawa.diagonalUnits (fun k => a (Equiv.swap i j k)) *
          (v : Langlands.GeneralLinear r ℂ) *
            (chart i j hj ((a j : ℂ) / (a i : ℂ) * y + u.val i j) * x) := by
  obtain ⟨v, hv⟩ := chart_mul_unipotent hj u ((a j : ℂ) / (a i : ℂ) * y)
  refine ⟨v, ?_⟩
  rw [← mul_assoc, ← mul_assoc, chart_mul_diagonal hj, mul_assoc _ (chart i j hj _) _, hv]
  simp only [mul_assoc]

/-- `h(s x(y) diag(a) u x) = χδ^{1/2}(a ∘ τ) h(s x((aⱼ/aᵢ) y + u_ij) x)` for `h` in a principal
series. -/
theorem apply_chart_mul_iwasawa {χ : ℕ → ℂˣ → ℂ} {h : Langlands.GeneralLinear r ℂ → ℂ}
    (hh : h ∈ principalSeries ℂ r χ) (hj : (j : ℕ) = i + 1) (a : Fin r → ℂˣ)
    (u : upperUnipotent r ℂ) (x : Langlands.GeneralLinear r ℂ) (y : ℂ) :
    h (chart i j hj y * (Iwasawa.diagonalUnits a * (u : Langlands.GeneralLinear r ℂ) * x)) =
      principalSeriesCharacter ℂ r χ (fun k => a (Equiv.swap i j k)) *
        h (chart i j hj ((a j : ℂ) / (a i : ℂ) * y + u.val i j) * x) := by
  obtain ⟨v, hv⟩ := chart_mul_iwasawa hj a u x y
  rw [hv, hh.2]

/-- The derivative of `y ↦ h(s x(y) diag(a) u x)` is controlled by that of `w ↦ h(s x(w) x)`. -/
theorem norm_fderiv_chart_iwasawa_le {χ : ℕ → ℂˣ → ℂ} {h : Langlands.GeneralLinear r ℂ → ℂ}
    (hh : h ∈ principalSeries ℂ r χ) (hj : (j : ℕ) = i + 1) (a : Fin r → ℂˣ)
    (u : upperUnipotent r ℂ) (x : Langlands.GeneralLinear r ℂ) (y : ℂ) :
    ‖fderiv ℝ (fun y => h (chart i j hj y *
        (Iwasawa.diagonalUnits a * (u : Langlands.GeneralLinear r ℂ) * x))) y‖ ≤
      ‖principalSeriesCharacter ℂ r χ (fun k => a (Equiv.swap i j k))‖ *
        ‖(a j : ℂ) / (a i : ℂ)‖ *
          ‖fderiv ℝ (fun w => h (chart i j hj w * x)) ((a j : ℂ) / (a i : ℂ) * y + u.val i j)‖ := by
  set c : ℂ := (a j : ℂ) / (a i : ℂ)
  set P := principalSeriesCharacter ℂ r χ (fun k => a (Equiv.swap i j k))
  set ψ : ℂ → ℂ := fun w => h (chart i j hj w * x) with hψdef
  have hfun : (fun y => h (chart i j hj y *
      (Iwasawa.diagonalUnits a * (u : Langlands.GeneralLinear r ℂ) * x))) =
      fun y => P * ψ (c * y + u.val i j) :=
    funext fun y => apply_chart_mul_iwasawa hh hj a u x y
  have hψ : DifferentiableAt ℝ ψ (c * y + u.val i j) :=
    (contDiff_apply_chart_mul hh hj x).differentiable (by simp) _
  have hA : HasFDerivAt (fun y : ℂ => c * y + u.val i j) (c • ContinuousLinearMap.id ℝ ℂ) y := by
    have := ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul c).add_const (u.val i j)
    convert this using 1
    funext y'
    simp [smul_eq_mul]
  have hd : HasFDerivAt (fun y => P * ψ (c * y + u.val i j))
      (P • (fderiv ℝ ψ (c * y + u.val i j)).comp (c • ContinuousLinearMap.id ℝ ℂ)) y :=
    (hψ.hasFDerivAt.comp y hA).const_mul P
  rw [hfun, hd.fderiv]
  have hid : ‖c • ContinuousLinearMap.id ℝ ℂ‖ ≤ ‖c‖ :=
    calc ‖c • ContinuousLinearMap.id ℝ ℂ‖ ≤ ‖c‖ * ‖ContinuousLinearMap.id ℝ ℂ‖ :=
          ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ ‖c‖ * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg c)
      _ = ‖c‖ := mul_one _
  calc ‖P • (fderiv ℝ ψ (c * y + u.val i j)).comp (c • ContinuousLinearMap.id ℝ ℂ)‖
      ≤ ‖P‖ * (‖fderiv ℝ ψ (c * y + u.val i j)‖ * ‖c • ContinuousLinearMap.id ℝ ℂ‖) :=
        (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ ‖P‖ * (‖fderiv ℝ ψ (c * y + u.val i j)‖ * ‖c‖) := by gcongr
    _ = ‖P‖ * ‖c‖ * ‖fderiv ℝ ψ (c * y + u.val i j)‖ := by ring

/-! ## Change of variables -/

/-- Under `y ↦ c y + b` with `c ≠ 0`, the lower integrals for `|dz ∧ dz̄|` scale by one constant. -/
theorem exists_lintegral_comp_mul_add {c : ℂ} (hc : c ≠ 0) (b : ℂ) :
    ∃ K : ℝ≥0∞, ∀ F : ℂ → ℝ≥0∞, Measurable F →
      ∫⁻ y, F (c * y + b) ∂complexStandardMeasure.measure =
        K * ∫⁻ w, F w ∂complexStandardMeasure.measure := by
  set μ := complexStandardMeasure.measure
  let f : ℂ →ₗ[ℝ] ℂ := LinearMap.mulLeft ℝ c
  have hdet : LinearMap.det f ≠ 0 := by
    let e : ℂ ≃ₗ[ℝ] ℂ := (LinearEquiv.smulOfNeZero ℂ ℂ c hc).restrictScalars ℝ
    have hfe : f = (e : ℂ →ₗ[ℝ] ℂ) := by
      ext w
      simp [f, e, smul_eq_mul]
    rw [hfe]
    exact (LinearEquiv.isUnit_det' e).ne_zero
  refine ⟨ENNReal.ofReal |(LinearMap.det f)⁻¹|, fun F hF => ?_⟩
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet
  have hfm : Measurable f := (LinearMap.continuous_of_finiteDimensional f).measurable
  have hf : ∀ y, f y = c * y := fun y => by simp [f]
  calc ∫⁻ y, F (c * y + b) ∂μ = ∫⁻ y, (fun w => F (w + b)) (f y) ∂μ := by simp only [hf]
    _ = ∫⁻ w, F (w + b) ∂(Measure.map f μ) :=
        (lintegral_map (hF.comp (measurable_add_const b)) hfm).symm
    _ = _ := by rw [hmap, lintegral_smul_measure, lintegral_add_right_eq_self, smul_eq_mul]

/-! ## The comparison parameter and the spherical majorant -/

/-- The real parameter `μ = Re t + (eᵢ - eⱼ)/2`. -/
def shiftParam (i j : Fin r) (t : Fin r → ℂ) : Fin r → ℂ :=
  fun l => (((t l).re + if l = i then 1 / 2 else if l = j then -(1 / 2) else 0 : ℝ) : ℂ)

/-- The spherical majorant with parameter `shiftParam i j t`. -/
def majorant (i j : Fin r) (t : Fin r → ℂ) : Langlands.GeneralLinear r ℂ → ℂ :=
  sphericalMajorant r (fun l => if h : l < r then (shiftParam i j t ⟨l, h⟩).re else 0)

theorem radialChar_eq (t : Fin r → ℂ) :
    radialChar (fun l => if h : l < r then (shiftParam i j t ⟨l, h⟩).re else 0) =
      kpComplexCharacterFamily 0 (shiftParam i j t) := by
  funext l z
  unfold radialChar kpComplexCharacterFamily
  split_ifs with h
  · simp [kpComplexCharacter, shiftParam, h]
  · simp [h]

theorem majorant_mem (t : Fin r → ℂ) :
    majorant i j t ∈ principalSeries ℂ r (kpComplexCharacterFamily 0 (shiftParam i j t)) := by
  have h := (Submodule.mem_inf.mp (sphericalMajorant_mem r
    (fun l => if h : l < r then (shiftParam i j t ⟨l, h⟩).re else 0))).1
  rwa [radialChar_eq] at h

theorem majorant_unitary (t : Fin r → ℂ) {k : Langlands.GeneralLinear r ℂ}
    (hk : k ∈ unitaryCompact ℂ r) : majorant i j t k = 1 := by
  let κ : Matrix.unitaryGroup (Fin r) ℂ := ⟨k.val, hk⟩
  have hκ : Unitary.toUnits κ = k := Units.ext rfl
  rw [← hκ, majorant, sphericalMajorant, ComplexPrincipalSeriesExtension.extension_unitary]

theorem majorant_mul_unitary (t : Fin r → ℂ) (x : Langlands.GeneralLinear r ℂ)
    {κ : Langlands.GeneralLinear r ℂ} (hκ : κ ∈ unitaryCompact ℂ r) :
    majorant i j t (x * κ) = majorant i j t x := by
  obtain ⟨a, u, k, hk, rfl⟩ := ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary x
  have hm := majorant_mem (i := i) (j := j) t
  rw [mul_assoc _ k κ, hm.2, hm.2, majorant_unitary t hk,
    majorant_unitary t (mul_mem hk hκ)]

theorem norm_principalSeriesCharacter_pos (k : Fin r → ℤ) (s : Fin r → ℂ) (a : Fin r → ℂˣ) :
    0 < ‖principalSeriesCharacter ℂ r (kpComplexCharacterFamily k s) a‖ := by
  rw [ComplexPartialJacquet.norm_principalSeriesCharacter
    (kpComplexCharacterFamily_isPhasePower k s)]
  exact Finset.prod_pos fun l _ =>
    Real.rpow_pos_of_pos (norm_pos_iff.mpr (a l).ne_zero) _

theorem majorant_ne_zero (t : Fin r → ℂ) (x : Langlands.GeneralLinear r ℂ) :
    majorant i j t x ≠ 0 := by
  obtain ⟨a, u, k, hk, rfl⟩ := ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary x
  rw [(majorant_mem t).2, majorant_unitary t hk, mul_one, ← norm_ne_zero_iff]
  exact (norm_principalSeriesCharacter_pos 0 _ a).ne'

/-- `‖χ_μ δ^{1/2}(a ∘ τ)‖ = ‖χ_t δ^{1/2}(a ∘ τ)‖ · |aⱼ/aᵢ|` for `μ = shiftParam i j t`. -/
theorem norm_principalSeriesCharacter_shiftParam (k k' : Fin r → ℤ) (t : Fin r → ℂ)
    (hj : (j : ℕ) = i + 1) (a : Fin r → ℂˣ) :
    ‖principalSeriesCharacter ℂ r (kpComplexCharacterFamily k' (shiftParam i j t))
        (fun l => a (Equiv.swap i j l))‖ =
      ‖principalSeriesCharacter ℂ r (kpComplexCharacterFamily k t)
          (fun l => a (Equiv.swap i j l))‖ * ‖(a j : ℂ) / (a i : ℂ)‖ := by
  have hij : i ≠ j := ne_of_val_eq_succ hj
  rw [ComplexPartialJacquet.norm_principalSeriesCharacter
      (kpComplexCharacterFamily_isPhasePower k' _),
    ComplexPartialJacquet.norm_principalSeriesCharacter
      (kpComplexCharacterFamily_isPhasePower k t)]
  set δ : Fin r → ℝ := fun l => if l = i then 1 / 2 else if l = j then -(1 / 2) else 0 with hδ
  have hexp : ∀ (s : Fin r → ℂ) (l : Fin r), kpExponent s (l : ℕ) = s l := fun s l => by
    simp [kpExponent]
  have hfac : ∀ l : Fin r,
      ‖(a (Equiv.swap i j l) : ℂ)‖ ^ (2 * ((kpExponent (shiftParam i j t) (l : ℕ)).re +
          ((r : ℝ) - 1) / 2 - (l : ℕ))) =
        ‖(a (Equiv.swap i j l) : ℂ)‖ ^ (2 * ((kpExponent t (l : ℕ)).re +
          ((r : ℝ) - 1) / 2 - (l : ℕ))) * ‖(a (Equiv.swap i j l) : ℂ)‖ ^ (2 * δ l) := by
    intro l
    have hpos : 0 < ‖(a (Equiv.swap i j l) : ℂ)‖ := norm_pos_iff.mpr (a _).ne_zero
    rw [← Real.rpow_add hpos, hexp, hexp]
    congr 1
    simp only [shiftParam, Complex.ofReal_re, hδ]
    ring
  rw [Finset.prod_congr rfl fun l _ => hfac l, Finset.prod_mul_distrib]
  congr 1
  rw [Fintype.prod_eq_mul i j hij (fun l hl => by simp [hδ, hl.1, hl.2])]
  have h2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  have h3 : (2 : ℝ) * -(1 / 2) = -1 := by norm_num
  simp only [hδ, hij.symm, ↓reduceIte, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [h2, h3, Real.rpow_one, Real.rpow_neg_one, norm_div, div_eq_mul_inv]

/-! ## Bounds on the unitary group -/

theorem lintegral_lt_top_of_decay {ψ : ℂ → ℂ} (hψ : Continuous ψ) {C p : ℝ} (hp : 2 < p)
    (hb : ∀ y, ‖ψ y‖ ≤ C * (1 + ‖y‖) ^ (-p)) :
    ∫⁻ y, ‖ψ y‖ₑ ∂complexStandardMeasure.measure < ⊤ := by
  rw [complexStandardMeasure_measure]
  exact (ComplexRegularizedTate.integrable_of_decay hψ hp hb).hasFiniteIntegral

/-- For `h` in the principal series of `(k, t)` with `Re(tᵢ - tⱼ) > -1/2`, the integrals
`∫ |∇_y h(s x(y) κ)| dy` are bounded on `U(r)`. -/
theorem exists_lintegral_fderiv_chart_unitary_le {k : Fin r → ℤ} {t : Fin r → ℂ}
    {h : Langlands.GeneralLinear r ℂ → ℂ}
    (hh : h ∈ principalSeries ℂ r (kpComplexCharacterFamily k t)) (hj : (j : ℕ) = i + 1)
    (hσ : -(1 / 2) < (t i - t j).re) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ κ ∈ unitaryCompact ℂ r,
      ∫⁻ y, ‖fderiv ℝ (fun y => h (chart i j hj y * κ)) y‖ₑ ∂complexStandardMeasure.measure ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_decay_chart hh hj (by linarith)
    (NormalizedIntertwining.Archimedean.CompactWords.isCompact_unitaryCompact (F := ℂ) (N := r))
  set p : ℝ := 3 + 2 * (t i - t j).re
  have hp : 2 < p := by simp only [p]; linarith
  set φ : ℂ → ℂ := fun y => ((C * (1 + ‖y‖) ^ (-p) : ℝ) : ℂ) with hφ
  have hφc : Continuous φ := by
    refine Complex.continuous_ofReal.comp (continuous_const.mul ?_)
    exact (continuous_const.add continuous_norm).rpow_const fun y =>
      Or.inl (add_pos_of_pos_of_nonneg one_pos (norm_nonneg y)).ne'
  have hφn : ∀ y, ‖φ y‖ = C * (1 + ‖y‖) ^ (-p) := fun y => by
    rw [hφ, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨∫⁻ y, ‖φ y‖ₑ ∂complexStandardMeasure.measure,
    (lintegral_lt_top_of_decay hφc hp fun y => (hφn y).le).ne, fun κ hκ => ?_⟩
  refine lintegral_mono fun y => ?_
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hφn]
  exact (hC κ hκ y).2

/-- The constant `c₀ = ∫ μ(s x(w)) dw` of the majorant. -/
def majorantConstant (i j : Fin r) (hj : (j : ℕ) = i + 1) (t : Fin r → ℂ) : ℝ≥0∞ :=
  ∫⁻ w, ‖majorant i j t (chart i j hj w * 1)‖ₑ ∂complexStandardMeasure.measure

theorem shiftParam_sub_re (hj : (j : ℕ) = i + 1) (t : Fin r → ℂ) :
    (shiftParam i j t i - shiftParam i j t j).re = (t i - t j).re + 1 := by
  have hij : i ≠ j := ne_of_val_eq_succ hj
  simp only [shiftParam, hij.symm, ↓reduceIte, Complex.sub_re, Complex.ofReal_re]
  ring

theorem lintegral_majorant_chart_unitary (hj : (j : ℕ) = i + 1) (t : Fin r → ℂ)
    {κ : Langlands.GeneralLinear r ℂ} (hκ : κ ∈ unitaryCompact ℂ r) :
    ∫⁻ w, ‖majorant i j t (chart i j hj w * κ)‖ₑ ∂complexStandardMeasure.measure =
      majorantConstant i j hj t := by
  unfold majorantConstant
  refine lintegral_congr fun w => ?_
  rw [majorant_mul_unitary t _ hκ, mul_one]

theorem majorantConstant_ne_top (hj : (j : ℕ) = i + 1) {t : Fin r → ℂ}
    (hσ : -(1 / 2) < (t i - t j).re) : majorantConstant i j hj t ≠ ⊤ := by
  have hσ' := shiftParam_sub_re hj t
  obtain ⟨C, hC⟩ := exists_decay_fiber (majorant_mem (i := i) (j := j) t) hj (by linarith) 1
  have hc : Continuous fun w => majorant i j t (chart i j hj w * 1) :=
    (contDiff_apply_chart_mul (majorant_mem t) hj 1).continuous
  exact (lintegral_lt_top_of_decay hc (by linarith) fun w => (hC w).1).ne

theorem majorantConstant_ne_zero (hj : (j : ℕ) = i + 1) (t : Fin r → ℂ) :
    majorantConstant i j hj t ≠ 0 := by
  have hc : Continuous fun w => majorant i j t (chart i j hj w * 1) :=
    (contDiff_apply_chart_mul (majorant_mem t) hj 1).continuous
  intro h0
  rw [majorantConstant, lintegral_eq_zero_iff hc.enorm.measurable] at h0
  have hne : ∀ w, ‖majorant i j t (chart i j hj w * 1)‖ₑ ≠ 0 := fun w => by
    rw [enorm_ne_zero]
    exact majorant_ne_zero t _
  have : complexStandardMeasure.measure (Set.univ : Set ℂ) = 0 := by
    have h1 := Filter.EventuallyEq.eventually h0
    rw [ae_iff] at h1
    convert h1 using 2
    ext w
    simpa using majorant_ne_zero t (ComplexSwapJacquet.chart i j hj w)
  exact (Measure.measure_univ_ne_zero.mpr (NeZero.ne complexStandardMeasure.measure)) this

/-! ## The comparison -/

/-- **Comparison with the majorant.** For `h` in the principal series of `(k, t)` with
`Re(tᵢ - tⱼ) > -1/2` there is `C < ∞` with
`∫ |∇_y h(s x(y) g)| dy ≤ C ∫ μ(s x(y) g) dy` for every `g`. -/
theorem exists_lintegral_fderiv_chart_le {k : Fin r → ℤ} {t : Fin r → ℂ}
    {h : Langlands.GeneralLinear r ℂ → ℂ}
    (hh : h ∈ principalSeries ℂ r (kpComplexCharacterFamily k t)) (hj : (j : ℕ) = i + 1)
    (hσ : -(1 / 2) < (t i - t j).re) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : Langlands.GeneralLinear r ℂ,
      ∫⁻ y, ‖fderiv ℝ (fun y => h (chart i j hj y * g)) y‖ₑ ∂complexStandardMeasure.measure ≤
        C * ∫⁻ y, ‖majorant i j t (chart i j hj y * g)‖ₑ ∂complexStandardMeasure.measure := by
  obtain ⟨CΘ, hCΘ, hΘ⟩ := exists_lintegral_fderiv_chart_unitary_le hh hj hσ
  set c₀ := majorantConstant i j hj t
  have hc₀ : c₀ ≠ 0 := majorantConstant_ne_zero hj t
  have hc₀' : c₀ ≠ ⊤ := majorantConstant_ne_top hj hσ
  refine ⟨CΘ / c₀, ENNReal.div_ne_top hCΘ hc₀, fun g => ?_⟩
  obtain ⟨a, u, κ, hκ, rfl⟩ := ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary g
  set c : ℂ := (a j : ℂ) / (a i : ℂ)
  have hc : c ≠ 0 := div_ne_zero (a j).ne_zero (a i).ne_zero
  obtain ⟨K, hK⟩ := exists_lintegral_comp_mul_add hc (u.val i j)
  set X : ℝ := ‖principalSeriesCharacter ℂ r (kpComplexCharacterFamily k t)
    (fun l => a (Equiv.swap i j l))‖ * ‖c‖
  have hψm : Measurable fun w => ‖fderiv ℝ (fun w => h (chart i j hj w * κ)) w‖ₑ :=
    ((contDiff_apply_chart_mul hh hj κ).continuous_fderiv (by simp)).enorm.measurable
  have hΨm : Measurable fun w => ‖majorant i j t (chart i j hj w * κ)‖ₑ :=
    (contDiff_apply_chart_mul (majorant_mem t) hj κ).continuous.enorm.measurable
  have hL : ∫⁻ y, ‖fderiv ℝ (fun y => h (chart i j hj y *
      (Iwasawa.diagonalUnits a * (u : Langlands.GeneralLinear r ℂ) * κ))) y‖ₑ
        ∂complexStandardMeasure.measure ≤ ENNReal.ofReal X * (K * CΘ) := by
    calc _ ≤ ∫⁻ y, ENNReal.ofReal X *
          ‖fderiv ℝ (fun w => h (chart i j hj w * κ)) (c * y + u.val i j)‖ₑ
            ∂complexStandardMeasure.measure := by
          refine lintegral_mono fun y => ?_
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (norm_fderiv_chart_iwasawa_le hh hj a u κ y)
      _ = ENNReal.ofReal X * (K * ∫⁻ w, ‖fderiv ℝ (fun w => h (chart i j hj w * κ)) w‖ₑ
            ∂complexStandardMeasure.measure) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hK _ hψm]
      _ ≤ ENNReal.ofReal X * (K * CΘ) := by gcongr; exact hΘ κ hκ
  have hR : ∫⁻ y, ‖majorant i j t (chart i j hj y *
      (Iwasawa.diagonalUnits a * (u : Langlands.GeneralLinear r ℂ) * κ))‖ₑ
        ∂complexStandardMeasure.measure = ENNReal.ofReal X * (K * c₀) := by
    have hnorm : ‖principalSeriesCharacter ℂ r
        (kpComplexCharacterFamily 0 (shiftParam i j t)) (fun l => a (Equiv.swap i j l))‖ₑ =
        ENNReal.ofReal X := by
      rw [← ofReal_norm, norm_principalSeriesCharacter_shiftParam k 0 t hj a]
    simp_rw [apply_chart_mul_iwasawa (majorant_mem t) hj a u κ, enorm_mul, hnorm]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hK _ hΨm,
      lintegral_majorant_chart_unitary hj t hκ]
  rw [hR]
  calc _ ≤ ENNReal.ofReal X * (K * CΘ) := hL
    _ = ENNReal.ofReal X * (K * (CΘ / c₀ * c₀)) := by rw [ENNReal.div_mul_cancel hc₀ hc₀']
    _ = CΘ / c₀ * (ENNReal.ofReal X * (K * c₀)) := by ring

/-! ## Integrability of the continuation integrand -/

/-- The point `g_X = w₁⁻¹ n(X)` of the stage coordinates. -/
abbrev stagePoint (i j : Fin r) (X : InversionRoot (cofactor i j) → ℂ) :
    Langlands.GeneralLinear r ℂ :=
  (permutation r ℂ (cofactor i j))⁻¹ * ((inversionCoordinates (F := ℂ) (cofactor i j)).symm X).val

theorem continuous_stagePoint (i j : Fin r) : Continuous (stagePoint i j) :=
  continuous_const.mul
    (continuous_subtype_val.comp (inversionCoordinates (F := ℂ) (cofactor i j)).symm.continuous)

/-- The derivative `chartDeriv` is jointly continuous. -/
theorem continuous_chartDeriv_comp {χ : ℕ → ℂˣ → ℂ} {h : Langlands.GeneralLinear r ℂ → ℂ}
    (hh : h ∈ principalSeries ℂ r χ) (hj : (j : ℕ) = i + 1) {α : Type*} [TopologicalSpace α]
    {G : α → Langlands.GeneralLinear r ℂ} (hG : Continuous G) :
    Continuous (fun q : α × ℂ => chartDeriv hj h (G q.1) q.2) := by
  set U : Set (ℂ × Matrix (Fin r) (Fin r) ℂ) := {p | IsUnit p.2} with hUdef
  have hU : IsOpen U := Units.isOpen.preimage continuous_snd
  set E : ℂ × Matrix (Fin r) (Fin r) ℂ → ℂ :=
    fun p => unitsExtension h ((chart i j hj p.1 : Matrix (Fin r) (Fin r) ℂ) * p.2) with hEdef
  have hT : ContDiff ℝ ∞ fun w => (chart i j hj w : Matrix (Fin r) (Fin r) ℂ) :=
    contDiff_const.mul (contDiff_transvection i j)
  have hE : ContDiffOn ℝ ∞ E U :=
    (contDiffOn_unitsExtension hh.1).comp ((hT.comp contDiff_fst).mul contDiff_snd).contDiffOn
      fun p hp => (Units.isUnit (chart i j hj p.1)).mul hp
  have hfd : ContinuousOn (fderiv ℝ E) U := hE.continuousOn_fderiv_of_isOpen hU (by simp)
  have key : ∀ (g : Langlands.GeneralLinear r ℂ) (y : ℂ),
      chartDeriv hj h g y = fderiv ℝ E (y, (g : Matrix (Fin r) (Fin r) ℂ)) (1, 0) := by
    intro g y
    have hfun : (fun w => h (chart i j hj w * g)) =
        fun w => E (w, (g : Matrix (Fin r) (Fin r) ℂ)) := by
      funext w
      simp only [hEdef]
      rw [← Units.val_mul, unitsExtension_val]
    have hdiff : DifferentiableAt ℝ E (y, (g : Matrix (Fin r) (Fin r) ℂ)) :=
      (hE.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (Units.isUnit g))
    have h1 : HasFDerivAt (fun e : ℂ => (e, (g : Matrix (Fin r) (Fin r) ℂ)))
        (ContinuousLinearMap.inl ℝ ℂ (Matrix (Fin r) (Fin r) ℂ)) y :=
      hasFDerivAt_prodMk_left y _
    have hd := hdiff.hasFDerivAt.comp y h1
    have hl := (hd.hasLineDerivAt 1).lineDeriv
    simp only [Function.comp_def] at hl
    rw [chartDeriv, hfun, hl]
    simp
  have hc : Continuous fun q : α × ℂ =>
      fderiv ℝ E (q.2, ((G q.1 : Langlands.GeneralLinear r ℂ) : Matrix (Fin r) (Fin r) ℂ)) :=
    hfd.comp_continuous (continuous_snd.prodMk (Units.continuous_val.comp (hG.comp continuous_fst)))
      fun q => Units.isUnit (G q.1)
  exact (hc.clm_apply (continuous_const (y := ((1 : ℂ), (0 : Matrix (Fin r) (Fin r) ℂ))))).congr
    fun q => (key (G q.1) q.2).symm

/-- **Integrability of the continuation integrand.** For `h` in the principal series of `(k, t)`
with `Re(tᵢ - tⱼ) > -1/2` and `shiftParam i j t` dominant, the function
`(X, y) ↦ ∂₁[h(s x(y) g_X)]` is integrable for the product measure. -/
theorem integrable_chartDeriv {k : Fin r → ℤ} {t : Fin r → ℂ}
    {h : Langlands.GeneralLinear r ℂ → ℂ}
    (hh : h ∈ principalSeries ℂ r (kpComplexCharacterFamily k t)) (hj : (j : ℕ) = i + 1)
    (hσ : -(1 / 2) < (t i - t j).re) (hμ : shiftParam i j t ∈ kpComplexDominantRegion r) :
    Integrable (fun q : (InversionRoot (cofactor i j) → ℂ) × ℂ =>
        chartDeriv hj h (stagePoint i j q.1) q.2)
      ((kpComplexCoordinateMeasure (InversionRoot (cofactor i j))).prod
        complexStandardMeasure.measure) := by
  have hcont := continuous_chartDeriv_comp hh hj (continuous_stagePoint i j)
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  obtain ⟨C, hC, hcomp⟩ := exists_lintegral_fderiv_chart_le hh hj hσ
  have hΨ := majorant_mem (i := i) (j := j) t
  have hfin : ∫⁻ x, ‖kpComplexCoordinateJacquetIntegrand (majorant i j t) x‖ₑ
      ∂kpComplexCoordinateMeasure (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r))) < ⊤ := by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := j.2; omega⟩
    exact (integrable_kpComplexCoordinateJacquetIntegrand
      (kpComplexCharacterFamily_isPhasePower 0 (shiftParam i j t))
      (isStrictlyDominant_kpExponent hμ) hΨ.1.continuous hΨ.2).hasFiniteIntegral
  rw [lintegral_kpComplexCoordinateJacquetIntegrand_eq_stages hj hΨ.1.continuous] at hfin
  unfold HasFiniteIntegral
  rw [lintegral_prod _ hcont.enorm.aemeasurable]
  calc ∫⁻ X, ∫⁻ y, ‖chartDeriv hj h (stagePoint i j X) y‖ₑ ∂complexStandardMeasure.measure
        ∂kpComplexCoordinateMeasure (InversionRoot (cofactor i j))
      ≤ ∫⁻ X, C * ∫⁻ y, ‖majorant i j t (chart i j hj y * stagePoint i j X)‖ₑ
          ∂complexStandardMeasure.measure
        ∂kpComplexCoordinateMeasure (InversionRoot (cofactor i j)) := by
        refine lintegral_mono fun X => ?_
        refine le_trans (lintegral_mono fun y => ?_) (hcomp (stagePoint i j X))
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (norm_chartDeriv_le hh hj _ y)
    _ = C * ∫⁻ X, ∫⁻ y, ‖majorant i j t (chart i j hj y * stagePoint i j X)‖ₑ
          ∂complexStandardMeasure.measure
        ∂kpComplexCoordinateMeasure (InversionRoot (cofactor i j)) :=
        lintegral_const_mul' _ _ hC
    _ < ⊤ := ENNReal.mul_lt_top hC.lt_top hfin

end Langlands.KazhdanPatterson.SimpleIntegrability
