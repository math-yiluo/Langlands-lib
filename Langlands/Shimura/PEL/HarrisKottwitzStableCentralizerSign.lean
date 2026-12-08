import Langlands.Shimura.PEL.HarrisKottwitzCentralizerSign

/-! # The Harris centralizer sign on stable classes with equal multiplicities -/

noncomputable section

open NumberField Algebra Module Matrix
open scoped Classical BigOperators TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzReal

section SignatureForm

variable {n : ℕ}

local notation "M₀" => Matrix (Fin n) (Fin n) ℂ
local notation "V₀" => (Fin n → ℂ)

/-- The Hermitian form `x* J_r y` of the signature matrix `J_r`. -/
def signatureForm (r : ℕ) (x y : V₀) : ℂ := dotProduct (star x) (signatureMatrix n r *ᵥ y)

/-- The Hermitian norm `Re (x* J_r x)`. -/
def signatureNorm (r : ℕ) (x : V₀) : ℝ := (signatureForm r x x).re

theorem signatureForm_smul_smul (r : ℕ) (a b : ℂ) (x y : V₀) :
    signatureForm r (a • x) (b • y) = star a * b * signatureForm r x y := by
  unfold signatureForm
  rw [star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

theorem signatureForm_add_left (r : ℕ) (x x' y : V₀) :
    signatureForm r (x + x') y = signatureForm r x y + signatureForm r x' y := by
  unfold signatureForm
  rw [star_add, add_dotProduct]

theorem signatureForm_add_right (r : ℕ) (x y y' : V₀) :
    signatureForm r x (y + y') = signatureForm r x y + signatureForm r x y' := by
  unfold signatureForm
  rw [Matrix.mulVec_add, dotProduct_add]

theorem signatureForm_sum_sum {ι : Type*} (r : ℕ) (s : Finset ι) (v : ι → V₀) :
    signatureForm r (∑ i ∈ s, v i) (∑ i ∈ s, v i) =
      ∑ i ∈ s, ∑ j ∈ s, signatureForm r (v i) (v j) := by
  unfold signatureForm
  rw [star_sum, Matrix.mulVec_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_sum]

/-- A similitude of `J_r` with real multiplier `ν` multiplies the form by `ν`. -/
theorem signatureForm_mulVec (r : ℕ) (u : M₀ˣ) (ν : ℝ)
    (hu : (u : M₀) * signatureAdjoint n r u.val = algebraMap ℝ M₀ ν) (x y : V₀) :
    signatureForm r (u.val *ᵥ x) (u.val *ᵥ y) = ν * signatureForm r x y := by
  let J := signatureMatrix n r
  have hJ : J * J = 1 := signatureMatrix_sq n r
  have hadj : signatureAdjoint n r u.val * u.val = algebraMap ℝ M₀ ν := by
    have h := calc
        signatureAdjoint n r u.val =
          ((u⁻¹ : M₀ˣ) : M₀) * (u.val * signatureAdjoint n r u.val) := by
            rw [← mul_assoc, u.inv_mul, one_mul]
        _ = ((u⁻¹ : M₀ˣ) : M₀) * algebraMap ℝ M₀ ν := by rw [hu]
    rw [h, mul_assoc, Algebra.commutes ν u.val, ← mul_assoc, u.inv_mul, one_mul]
  change (J * u.val.conjTranspose * J) * u.val = _ at hadj
  have hgram : u.val.conjTranspose * J * u.val = ν • J := by
    have h := congrArg (J * ·) hadj
    calc
      _ = J * ((J * u.val.conjTranspose * J) * u.val) := by
        rw [show J * ((J * u.val.conjTranspose * J) * u.val) =
          (J * J) * u.val.conjTranspose * J * u.val by simp only [mul_assoc]]
        rw [hJ, one_mul]
      _ = J * algebraMap ℝ M₀ ν := h
      _ = _ := by rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  unfold signatureForm
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hgram, Matrix.smul_mulVec, dotProduct_smul,
    Complex.real_smul]

/-- For eigenvectors `u x = z x`, `u y = w y` of such a similitude,
`(z̄ w - ν) ⟨x, y⟩ = 0`. -/
theorem signatureForm_eigen (r : ℕ) (u : M₀ˣ) (ν : ℝ)
    (hu : (u : M₀) * signatureAdjoint n r u.val = algebraMap ℝ M₀ ν) {z w : ℂ} {x y : V₀}
    (hx : u.val *ᵥ x = z • x) (hy : u.val *ᵥ y = w • y) :
    (star z * w - ν) * signatureForm r x y = 0 := by
  have h := signatureForm_mulVec r u ν hu x y
  rw [hx, hy, signatureForm_smul_smul] at h
  linear_combination h

/-- Eigenvectors for distinct eigenvalues of absolute square `ν ≠ 0` are orthogonal. -/
theorem signatureForm_eq_zero_of_fixed (r : ℕ) (u : M₀ˣ) (ν : ℝ) (hν : ν ≠ 0)
    (hu : (u : M₀) * signatureAdjoint n r u.val = algebraMap ℝ M₀ ν) {z w : ℂ} {x y : V₀}
    (hx : u.val *ᵥ x = z • x) (hy : u.val *ᵥ y = w • y) (hz : Complex.normSq z = ν)
    (hzw : z ≠ w) : signatureForm r x y = 0 := by
  have h := signatureForm_eigen r u ν hu hx hy
  have hne : star z * w - ν ≠ 0 := by
    intro h0
    have hzz : star z * z = (ν : ℂ) := by
      rw [← hz, Complex.normSq_eq_conj_mul_self]
      rfl
    have hz0 : star z ≠ 0 := by
      intro h1
      rw [h1, zero_mul] at hzz
      exact hν (by exact_mod_cast hzz.symm)
    have : star z * (w - z) = 0 := by linear_combination h0 - hzz
    exact hzw ((sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hz0)).symm)
  exact (mul_eq_zero.mp h).resolve_left hne

/-- An eigenvector whose eigenvalue does not have absolute square `ν` is isotropic. -/
theorem signatureNorm_eq_zero_of_not_fixed (r : ℕ) (u : M₀ˣ) (ν : ℝ)
    (hu : (u : M₀) * signatureAdjoint n r u.val = algebraMap ℝ M₀ ν) {z : ℂ} {x : V₀}
    (hx : u.val *ᵥ x = z • x) (hz : Complex.normSq z ≠ ν) : signatureNorm r x = 0 := by
  have h := signatureForm_eigen r u ν hu hx hx
  have hne : star z * z - ν ≠ 0 := by
    intro h0
    apply hz
    have : (Complex.normSq z : ℂ) = ν := by
      rw [Complex.normSq_eq_conj_mul_self]
      exact sub_eq_zero.mp h0
    exact_mod_cast this
  unfold signatureNorm
  rw [(mul_eq_zero.mp h).resolve_left hne, Complex.zero_re]

/-- If the coordinates of index at least `r` vanish, the signature value is
the squared Euclidean norm. -/
theorem signatureNorm_eq_sum (r : ℕ) (x : V₀) (hx : ∀ i : Fin n, r ≤ i.val → x i = 0) :
    signatureNorm r x = ∑ i : Fin n, Complex.normSq (x i) := by
  have hJ : signatureMatrix n r *ᵥ x = x := by
    funext i
    rw [signatureMatrix, Matrix.mulVec_diagonal]
    by_cases hi : i.val < r
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hi), one_mul]
    · rw [hx i (not_lt.mp hi), mul_zero]
  unfold signatureNorm signatureForm
  rw [hJ]
  change Complex.reCLM (∑ i : Fin n, star (x i) * x i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (star (x i)) (x i), Complex.star_def, Complex.mul_conj]
  rfl

theorem signatureNorm_nonneg (r : ℕ) (x : V₀) (hx : ∀ i : Fin n, r ≤ i.val → x i = 0) :
    0 ≤ signatureNorm r x := by
  rw [signatureNorm_eq_sum r x hx]
  exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _

/-- An eigenspace of dimension at least two contains a vector of positive norm. -/
theorem exists_signatureNorm_pos (hn : 0 < n) (r : ℕ) (hr : r = n - 1 ∨ r = n)
    (g : M₀) (hss : Module.End.IsSemisimple g.toLin') (z : ℂ)
    (hm : 1 < g.charpoly.rootMultiplicity z) :
    ∃ x : V₀, g *ᵥ x = z • x ∧ 0 < signatureNorm r x := by
  let W := Module.End.eigenspace g.toLin' z
  let j : Fin n := ⟨n - 1, by omega⟩
  let L : W →ₗ[ℂ] ℂ := (LinearMap.proj j).comp W.subtype
  have hW : 1 < finrank ℂ W := by
    have h := LinearMap.finrank_maxGenEigenspace_eq g.toLin' z
    rw [hss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, Matrix.charpoly_toLin'] at h
    change 1 < finrank ℂ (Module.End.eigenspace g.toLin' z)
    rwa [h]
  have hk : LinearMap.ker L ≠ ⊥ := by
    intro h
    have hl := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    rw [finrank_self] at hl
    exact (not_le_of_gt hW) hl
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff (LinearMap.ker L)).mp hk
  let x : V₀ := y.val
  have hxj : x j = 0 := LinearMap.mem_ker.mp hy
  have hx0 : x ≠ 0 := fun h => hy0 (Subtype.ext h)
  have hvan : ∀ i : Fin n, r ≤ i.val → x i = 0 := by
    intro i hi
    have he : i = j := Fin.ext (by
      have hi' := i.isLt
      change i.val = n - 1
      rcases hr with rfl | rfl <;> omega)
    rw [he, hxj]
  obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (funext h)
  refine ⟨x, Module.End.mem_eigenspace_iff.mp y.property, ?_⟩
  rw [signatureNorm_eq_sum r x hvan]
  exact Finset.sum_pos' (fun k _ => Complex.normSq_nonneg (x k))
    ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩

end SignatureForm

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "I" => (E →+* ℝ)
local notation "M₀" => Matrix (Fin n) (Fin n) ℂ
local notation "r" τ:max => (if τ = C.distinguished then n - 1 else n)
local notation "m" γ:max τ:max => pointMatrices D C γ τ

/-- A negative eigenvector at a place, as in the definition of `centralizerSign`. -/
private abbrev hasNegativeEigenvector (γ : G) (τ : I) (z : ℂ) : Prop :=
  ∃ x : Fin n → ℂ, m γ τ *ᵥ x = z • x ∧ signatureNorm (r τ) x < 0

/-- The exponent of the signature part of `centralizerSign` at one place. -/
private def placeSignatureCount (γ : G) (τ : I) : ℕ :=
  ∑ z ∈ (m γ τ).charpoly.roots.toFinset,
    if Complex.normSq z = (multiplier σ γ : ℝ) then
      if hasNegativeEigenvector D C γ τ z then (m γ τ).charpoly.rootMultiplicity z - 1 else 0
    else 0

private theorem mem_roots_of_eigenvector (g : M₀) {z : ℂ} {x : Fin n → ℂ}
    (hx : g *ᵥ x = z • x) (hx0 : x ≠ 0) : z ∈ g.charpoly.roots := by
  have hev : Module.End.HasEigenvector (Matrix.toLin' g) z x :=
    Module.End.hasEigenvector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mpr (by rw [Matrix.toLin'_apply]; exact hx), hx0⟩
  have hroot := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ z).mp
    (Module.End.hasEigenvalue_of_hasEigenvector hev)
  rw [Matrix.charpoly_toLin'] at hroot
  exact (Polynomial.mem_roots (Matrix.charpoly_monic g).ne_zero).mpr hroot

/-- **The signature count at one place.** If all eigenvalues of a semisimple point at the
place `τ` have the same multiplicity `k`, the signature exponent of `centralizerSign` at `τ`
is `k - 1` at the distinguished place and `0` elsewhere. -/
private theorem placeSignatureCount_eq (γ : G) (hγ : IsSemisimple D C γ) (τ : I) (k : ℕ)
    (hk : ∀ z ∈ (m γ τ).charpoly.roots, (m γ τ).charpoly.rootMultiplicity z = k) :
    placeSignatureCount D C γ τ = if τ = C.distinguished then k - 1 else 0 := by
  have hn : 0 < n := Nat.zero_lt_of_lt D.rank_gt_one
  set ν : ℝ := (multiplier σ γ : ℝ) with hνdef
  have hν0 : ν ≠ 0 := (multiplier σ γ).ne_zero
  let u := pointMatrixUnitAt D C γ τ
  have huv : (u : M₀) = m γ τ := pointMatrixUnitAt_val D C γ τ
  have hu : (u : M₀) * signatureAdjoint n (r τ) u.val = algebraMap ℝ M₀ ν :=
    congrFun (pointMatrices_similitude D C γ) τ
  have hr : r τ = n - 1 ∨ r τ = n := by split_ifs <;> simp
  by_cases hτ : τ = C.distinguished
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hτ)]
    apply Finset.sum_eq_zero
    intro z _
    split_ifs with h1 h2
    · exfalso
      obtain ⟨x, -, hx⟩ := h2
      refine absurd hx (not_lt.mpr (signatureNorm_nonneg _ x fun i hi => ?_))
      simp only [hτ, ite_false] at hi
      exact absurd i.isLt (not_lt.mpr hi)
    · rfl
    · rfl
  rw [ite_eq_left_of_eq_true _ _ (eq_true hτ)]
  have hrτ : r τ = n - 1 := by simp [hτ]
  by_cases hk1 : k ≤ 1
  · rw [Nat.sub_eq_zero_of_le hk1]
    apply Finset.sum_eq_zero
    intro z hz
    rw [hk z (Multiset.mem_toFinset.mp hz), Nat.sub_eq_zero_of_le hk1]
    simp only [ite_self]
  push Not at hk1
  -- (A) every eigenvalue has absolute square `ν`
  have hfix : ∀ z ∈ (m γ τ).charpoly.roots, Complex.normSq z = ν := by
    intro z hz
    by_contra hne
    obtain ⟨x, hx, hpos⟩ := exists_signatureNorm_pos hn (r τ) hr (m γ τ) (hγ τ) z
      (by rw [hk z hz]; omega)
    have hx' : u.val *ᵥ x = z • x := by rw [huv]; exact hx
    rw [signatureNorm_eq_zero_of_not_fixed (r τ) u ν hu hx' hne] at hpos
    exact lt_irrefl 0 hpos
  -- (C) at most one eigenvalue has a negative eigenvector
  have huniq : ∀ z ∈ (m γ τ).charpoly.roots, ∀ w ∈ (m γ τ).charpoly.roots,
      hasNegativeEigenvector D C γ τ z → hasNegativeEigenvector D C γ τ w → z = w := by
    intro z hz w hw ⟨x, hx, hxn⟩ ⟨y, hy, hyn⟩
    by_contra hzw
    have hx' : u.val *ᵥ x = z • x := by rw [huv]; exact hx
    have hy' : u.val *ᵥ y = w • y := by rw [huv]; exact hy
    have hxy : signatureForm (r τ) x y = 0 :=
      signatureForm_eq_zero_of_fixed (r τ) u ν hν0 hu hx' hy' (hfix z hz) hzw
    have hyx : signatureForm (r τ) y x = 0 :=
      signatureForm_eq_zero_of_fixed (r τ) u ν hν0 hu hy' hx' (hfix w hw) (Ne.symm hzw)
    let j : Fin n := ⟨n - 1, by omega⟩
    let a : ℂ := y j
    let b : ℂ := -x j
    let v : Fin n → ℂ := a • x + b • y
    have hvj : v j = 0 := by
      simp only [v, a, b, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hvan : ∀ i : Fin n, r τ ≤ i.val → v i = 0 := by
      intro i hi
      have he : i = j := Fin.ext (by
        have hi' := i.isLt
        rw [hrτ] at hi
        change i.val = n - 1
        omega)
      rw [he, hvj]
    have hv := signatureNorm_nonneg (r τ) v hvan
    have hexp : signatureNorm (r τ) v =
        Complex.normSq a * signatureNorm (r τ) x + Complex.normSq b * signatureNorm (r τ) y := by
      unfold signatureNorm
      simp only [v, signatureForm_add_left, signatureForm_add_right, signatureForm_smul_smul,
        hxy, hyx, mul_zero, add_zero, zero_add]
      rw [Complex.add_re]
      congr 1
      · rw [show star a * a = (Complex.normSq a : ℂ) by
          rw [Complex.normSq_eq_conj_mul_self]; rfl, Complex.re_ofReal_mul]
      · rw [show star b * b = (Complex.normSq b : ℂ) by
          rw [Complex.normSq_eq_conj_mul_self]; rfl, Complex.re_ofReal_mul]
    by_cases hab : a = 0 ∧ b = 0
    · have hxj : x j = 0 := neg_eq_zero.mp hab.2
      have hxvan : ∀ i : Fin n, r τ ≤ i.val → x i = 0 := by
        intro i hi
        have he : i = j := Fin.ext (by
          have hi' := i.isLt
          rw [hrτ] at hi
          change i.val = n - 1
          omega)
        rw [he, hxj]
      exact absurd hxn (not_lt.mpr (signatureNorm_nonneg (r τ) x hxvan))
    · have hneg : Complex.normSq a * signatureNorm (r τ) x +
          Complex.normSq b * signatureNorm (r τ) y < 0 := by
        rcases not_and_or.mp hab with ha | hb
        · have ha' : 0 < Complex.normSq a := Complex.normSq_pos.mpr ha
          have := mul_neg_of_pos_of_neg ha' hxn
          have := mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg b) hyn.le
          linarith
        · have hb' : 0 < Complex.normSq b := Complex.normSq_pos.mpr hb
          have := mul_neg_of_pos_of_neg hb' hyn
          have := mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg a) hxn.le
          linarith
      rw [← hexp] at hneg
      exact absurd hv (not_le.mpr hneg)
  -- (B) some eigenvalue has a negative eigenvector
  obtain ⟨z₀, hz₀, hneg₀⟩ : ∃ z ∈ (m γ τ).charpoly.roots, hasNegativeEigenvector D C γ τ z := by
    let f := Matrix.toLin' (m γ τ)
    have htop : (⨆ μ, Module.End.eigenspace f μ) = ⊤ := by
      rw [_root_.eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top f]
      exact iSup_mono fun μ => ((hγ τ).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ).le
    let j : Fin n := ⟨n - 1, by omega⟩
    let e : Fin n → ℂ := Pi.single j 1
    have he : signatureNorm (r τ) e = -1 := by
      rw [hrτ]
      unfold signatureNorm signatureForm
      rw [signatureMatrix]
      have hj : ¬ (j.val < n - 1) := by simp [j]
      simp [e, dotProduct, Matrix.mulVec_diagonal, Pi.single_apply, hj]
    obtain ⟨c, hc, hcsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ e).mp
      (htop ▸ Submodule.mem_top)
    have hcv : ∀ μ, (m γ τ) *ᵥ c μ = μ • c μ := fun μ => by
      have := Module.End.mem_eigenspace_iff.mp (hc μ)
      rwa [Matrix.toLin'_apply] at this
    have hroot : ∀ μ, c μ ≠ 0 → μ ∈ (m γ τ).charpoly.roots := fun μ hμ =>
      mem_roots_of_eigenvector (m γ τ) (hcv μ) hμ
    have hesum : e = ∑ μ ∈ c.support, c μ := hcsum.symm
    have horth : ∀ μ ∈ c.support, ∀ μ' ∈ c.support, μ ≠ μ' →
        signatureForm (r τ) (c μ) (c μ') = 0 := by
      intro μ hμ μ' _ hne
      have hcμ := Finsupp.mem_support_iff.mp hμ
      have h1 : u.val *ᵥ c μ = μ • c μ := by rw [huv]; exact hcv μ
      have h2 : u.val *ᵥ c μ' = μ' • c μ' := by rw [huv]; exact hcv μ'
      exact signatureForm_eq_zero_of_fixed (r τ) u ν hν0 hu h1 h2 (hfix μ (hroot μ hcμ)) hne
    have hdiag : signatureNorm (r τ) e = ∑ μ ∈ c.support, signatureNorm (r τ) (c μ) := by
      unfold signatureNorm
      rw [hesum, signatureForm_sum_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      rw [Finset.sum_eq_single μ (fun μ' hμ' hne => horth μ hμ μ' hμ' (Ne.symm hne))
        (fun h => absurd hμ h)]
    have hlt : ∑ μ ∈ c.support, signatureNorm (r τ) (c μ) < ∑ μ ∈ c.support, (0 : ℝ) := by
      rw [← hdiag, he, Finset.sum_const_zero]
      norm_num
    obtain ⟨μ, hμ, hμneg⟩ := Finset.exists_lt_of_sum_lt hlt
    exact ⟨μ, hroot μ (Finsupp.mem_support_iff.mp hμ), c μ, hcv μ, hμneg⟩
  -- the count
  unfold placeSignatureCount
  rw [Finset.sum_eq_single z₀]
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hfix z₀ hz₀)), ite_eq_left_of_eq_true _ _ (eq_true hneg₀), hk z₀ hz₀]
  · intro z hz hne
    rw [ite_eq_left_of_eq_true _ _ (eq_true (hfix z (Multiset.mem_toFinset.mp hz)))]
    rw [ite_eq_right_of_eq_false _ _
      (eq_false (fun hz' => hne (huniq z (Multiset.mem_toFinset.mp hz) z₀ hz₀ hz' hneg₀)))]
  · intro h
    exact absurd (Multiset.mem_toFinset.mpr hz₀) h

private theorem sum_fixed_root_multiplicities_eq' {γ δ : G} (h : IsStablyConjugate D γ δ)
    (f : ℕ → ℕ) :
    (∑ τ : I, ∑ z ∈ (m γ τ).charpoly.roots.toFinset,
      if Complex.normSq z = (multiplier σ γ : ℝ) then f ((m γ τ).charpoly.rootMultiplicity z) else 0) =
    (∑ τ : I, ∑ z ∈ (m δ τ).charpoly.roots.toFinset,
      if Complex.normSq z = (multiplier σ δ : ℝ) then f ((m δ τ).charpoly.rootMultiplicity z) else 0) := by
  apply Finset.sum_congr rfl
  intro τ _
  rw [charpoly_eq_of_isStablyConjugate D C h τ, multiplier_eq_of_isStablyConjugate D h]

/-- **Constancy of the centralizer sign on a stable class.** Let `γ` be a semisimple real
point of the Harris similitude group such that, at every real place, all eigenvalues of `γ`
have the same multiplicity. Then every real point stably conjugate to `γ` has the same
centralizer sign `e(G_γ)`. -/
theorem centralizerSign_eq_of_isStablyConjugate_of_rootMultiplicity {γ δ : G}
    (hγ : IsSemisimple D C γ) (h : IsStablyConjugate D γ δ)
    (hk : ∀ τ : I, ∃ k : ℕ, ∀ z ∈ (m γ τ).charpoly.roots,
      (m γ τ).charpoly.rootMultiplicity z = k) :
    centralizerSign D C γ = centralizerSign D C δ := by
  have hδ := isSemisimple_of_isStablyConjugate D C h hγ
  have hp := charpoly_eq_of_isStablyConjugate D C h
  choose k hk using hk
  have hsig : ∑ τ : I, placeSignatureCount D C γ τ = ∑ τ : I, placeSignatureCount D C δ τ := by
    apply Finset.sum_congr rfl
    intro τ _
    rw [placeSignatureCount_eq D C γ hγ τ (k τ) (hk τ),
      placeSignatureCount_eq D C δ hδ τ (k τ) (by rw [← hp τ]; exact hk τ)]
  exact congrArg ((-1 : ℂ) ^ ·)
    (congrArg₂ Nat.add
      (sum_fixed_root_multiplicities_eq' D C h (fun k => (k / 2) * (k - k / 2))) hsig)

end Langlands.Shimura.KottwitzReal
