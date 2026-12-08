import Langlands.Shimura.PEL.HarrisEllipticDiagonalization
import Langlands.Shimura.PEL.HarrisNonEllipticDeformation
import Langlands.Shimura.PEL.HarrisKottwitzConjugationGeometry
import Langlands.Shimura.PEL.HarrisNormOneCoefficientTransfer
import Langlands.Shimura.PEL.HarrisRegularPseudoCoefficientReduction
import Langlands.Shimura.Unitary.HarrisRealMultiplierPositive
import Langlands.Shimura.Unitary.SignatureEllipticEigenbasis
import Langlands.Shimura.Unitary.SignatureEllipticFormBound

/-! # The signature form at a regular elliptic Harris point -/

noncomputable section

open NumberField Algebra Matrix Set Metric
open scoped ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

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
local notation "G₁" => ↥(normOne σ)
local notation "J" => signatureMatrix n (n - 1)

/-- At the distinguished place the signature matrix of a point is `diag(1, …, 1, -1)`. -/
theorem conjTranspose_pointMatrices_distinguished (γ : G) :
    (pointMatrices D C γ C.distinguished)ᴴ * J * pointMatrices D C γ C.distinguished =
      (((multiplier σ γ : ℝˣ) : ℝ) : ℂ) • J := by
  simpa using conjTranspose_pointMatrices_similitude D C γ C.distinguished

/-- A regular semisimple elliptic point of the norm-one group has multiplier one. -/
theorem multiplier_eq_one_of_isElliptic {y : G₁} (hreg : IsRegularSemisimple D C y.val)
    (hell : IsElliptic D C y.val) : ((multiplier σ y.val : ℝˣ) : ℝ) = 1 := by
  obtain ⟨δ, d, -, -, hnorm⟩ :=
    harrisEllipticDiagonalization D C y.val hreg.isSemisimple hell
  have hn : 0 < n := Nat.zero_lt_of_lt C.rank_gt_one
  have hnn : 0 ≤ ((multiplier σ y.val : ℝˣ) : ℝ) := by
    rw [← hnorm C.distinguished ⟨0, hn⟩]
    exact Complex.normSq_nonneg _
  rcases normOneMultiplier_eq_one_or_neg_one σ y with h | h
  · exact h
  · change ((multiplier σ y.val : ℝˣ) : ℝ) = -1 at h
    linarith

/-- At a regular semisimple elliptic point `y` of multiplier one, the signature pairing
`⟨W, Y W⟩_J`, with `Y` the matrix of `y` at the distinguished place, does not vanish on
nonzero vectors `W` of the closed negative cone `⟨W, W⟩_J ≤ 0`. -/
theorem form_ne_zero_of_isRegularSemisimple_of_isElliptic {y : G}
    (hreg : IsRegularSemisimple D C y) (hell : IsElliptic D C y)
    (hν : ((multiplier σ y : ℝˣ) : ℝ) = 1) {W : Fin n → ℂ} (hW : W ≠ 0)
    (hneg : (star W ⬝ᵥ (J *ᵥ W)).re ≤ 0) :
    star W ⬝ᵥ (J *ᵥ (pointMatrices D C y C.distinguished *ᵥ W)) ≠ 0 := by
  obtain ⟨δ, d, hconj, hdiag, hnorm⟩ :=
    harrisEllipticDiagonalization D C y hreg.isSemisimple hell
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  have hcy : c * y = δ * c := by rw [← hc, inv_mul_cancel_right]
  let τ := C.distinguished
  let Cm := pointMatrices D C c τ
  let e := d τ
  have hcm : Cm * pointMatrices D C y τ = diagonal e * Cm := by
    rw [← hdiag τ, ← pointMatrices_mul_apply, ← pointMatrices_mul_apply, hcy]
  have hsim := conjTranspose_pointMatrices_distinguished D C c
  have he : ∀ i, ‖e i‖ = 1 := by
    intro i
    have h := hnorm τ i
    rw [hν, Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (e i)]
  have hinj : Function.Injective e := by
    have hδ : IsRegularSemisimple D C δ :=
      IsRegularSemisimple.of_isStablyConjugate D C hreg (isStablyConjugate_of_isConj D hconj)
    have hr := hδ τ
    rw [hdiag τ, charpoly_roots_eq_of_mul_eq_diagonal (diagonal e) 1 e (by simp)] at hr
    exact fun i j hij => Multiset.inj_on_of_nodup_map hr i (Finset.mem_univ i)
      j (Finset.mem_univ j) hij
  have hU : Cm *ᵥ W ≠ 0 := by
    intro h0
    apply hW
    have h1 := pointMatrices_inv_mul D C c τ
    calc W = (pointMatrices D C c⁻¹ τ * Cm) *ᵥ W := by rw [h1, one_mulVec]
      _ = 0 := by rw [← mulVec_mulVec, h0, mulVec_zero]
  have htrans := form_conj_of_similitude hsim hcm W
  intro h0
  rw [h0, mul_zero] at htrans
  by_cases h2 : n = 2
  · subst h2
    exact signatureMatrix_two_diagonal_form_ne_zero he hinj hU htrans
  · have h3 : 3 ≤ n := by have := C.rank_gt_one; omega
    have hpos : 0 < ((multiplier σ c : ℝˣ) : ℝ) := D.realMultiplier_positive C (Or.inl h3) c
    have hself := form_self_of_similitude hsim W
    have hnegU : (star (Cm *ᵥ W) ⬝ᵥ (J *ᵥ (Cm *ᵥ W))).re ≤ 0 := by
      rw [hself, Complex.re_ofReal_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hpos.le hneg
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hnegU htrans
    exact signatureMatrix_diagonal_form_ne_zero he hinj hU hnegU htrans

section LastColumn

variable {m : ℕ} (D' : CentralSimpleUnitaryData E F A (m + 1))
  (C' : HarrisSignatureCharts D'.toSecondKindInvolution (m + 1) Φ)

local notation "G₁'" => ↥(normOne D'.rationalInvolution)
local notation "G₊'" => normOneUnitary D'.rationalInvolution
local notation "J'" => signatureMatrix (m + 1) m
local notation "last" => Fin.last m
local notation "mat" => (fun g : G₁' => pointMatrices D' C' g.val C'.distinguished)

private theorem last_basis_pairing (v : Fin (m + 1) → ℂ) :
    star (Pi.single last 1 : Fin (m + 1) → ℂ) ⬝ᵥ (J' *ᵥ v) = -v last := by
  rw [Pi.star_single, single_dotProduct]
  simp [signatureMatrix, mulVec_diagonal]

private theorem distinguished_matrix_unitary (g : G₊') :
    (mat g.val)ᴴ * J' * mat g.val = J' := by
  have hg : normOneMultiplier D'.rationalInvolution g.val = 1 := g.property
  have h := conjTranspose_pointMatrices_distinguished D' C' g.val.val
  change multiplier D'.rationalInvolution g.val.val = 1 at hg
  simpa [hg] using h

/-- On the multiplier-one subgroup, the last diagonal entry has modulus at least one. -/
theorem one_le_norm_distinguished_last (g : G₊') : 1 ≤ ‖mat g.val last last‖ := by
  let e : Fin (m + 1) → ℂ := Pi.single last 1
  have h := form_self_of_similitude (ν := 1) (by
    rw [one_smul]; exact distinguished_matrix_unitary D' C' g) e
  have he : star e ⬝ᵥ (J' *ᵥ e) = -1 := by
    rw [show e = Pi.single last 1 from rfl, last_basis_pairing, Pi.single_eq_same]
  rw [he, one_mul] at h
  have hcol : (mat g.val *ᵥ e) last = mat g.val last last := by
    simp [e, Matrix.col_apply]
  rw [← hcol]
  apply one_le_norm_last_of_form_re_le
  rw [h]
  simp

private theorem signature_pairing_real_smul (t : ℝ) (u v : Fin (m + 1) → ℂ) :
    star ((t : ℂ) • u) ⬝ᵥ (J' *ᵥ ((t : ℂ) • v)) =
      ((t ^ 2 : ℝ) : ℂ) * (star u ⬝ᵥ (J' *ᵥ v)) := by
  simp [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
    ← mul_assoc, pow_two]

/-- The last diagonal entry of `x⁻¹ y x` grows at least quadratically in the last
diagonal entry of `x`, uniformly when `y` ranges over a compact subset of the
regular elliptic set and `x` has multiplier one. -/
theorem exists_mul_sq_norm_distinguished_last_le_of_isCompact
    {K : Set G₁'} (hK : IsCompact K)
    (hreg : ∀ y ∈ K, IsRegularSemisimple D' C' y.val ∧ IsElliptic D' C' y.val) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (x : G₊') (y : G₁'), y ∈ K →
      ε * ‖mat x.val last last‖ ^ 2 ≤ ‖mat (x.val⁻¹ * y * x.val) last last‖ := by
  let B : Set (Fin (m + 1) → ℂ) :=
    Metric.sphere 0 1 ∩ {v | (star v ⬝ᵥ (J' *ᵥ v)).re ≤ 0}
  have hself : Continuous fun v : Fin (m + 1) → ℂ => (star v ⬝ᵥ (J' *ᵥ v)).re := by
    simp only [dotProduct, mulVec, Pi.star_apply]
    fun_prop
  have hB : IsCompact B := (isCompact_sphere _ _).inter_right (isClosed_le hself continuous_const)
  let f (p : (Fin (m + 1) → ℂ) × G₁') :=
    ‖star p.1 ⬝ᵥ (J' *ᵥ (mat p.2 *ᵥ p.1))‖
  have hm : Continuous (mat : G₁' → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :=
    (continuous_apply C'.distinguished).comp
      ((continuous_pointMatrices D' C').comp continuous_subtype_val)
  have hf : Continuous f := by
    dsimp [f]
    simp only [dotProduct, mulVec, Pi.star_apply]
    refine (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).star.mul
        (continuous_finsetSum _ fun j _ => continuous_const.mul
          (continuous_finsetSum _ fun k _ => ((hm.matrix_elem j k).comp continuous_snd).mul
            ((continuous_apply k).comp continuous_fst)))).norm
  obtain ⟨ε, hε, hmin⟩ :
      ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ B ×ˢ K, ε ≤ f p := by
    by_cases hne : (B ×ˢ K).Nonempty
    · obtain ⟨p, hp, hmin⟩ := (hB.prod hK).exists_isMinOn hne hf.continuousOn
      obtain ⟨hr, he⟩ := hreg p.2 hp.2
      have hv : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp hp.1.1
      have hnonzero : p.1 ≠ 0 := by
        intro h
        simp [h] at hv
      have hpos : 0 < f p := norm_pos_iff.mpr
        (form_ne_zero_of_isRegularSemisimple_of_isElliptic D' C' hr he
          (multiplier_eq_one_of_isElliptic D' C' hr he) hnonzero hp.1.2)
      exact ⟨f p, hpos, fun _ hq => hmin hq⟩
    · exact ⟨1, one_pos, fun p hp => (hne ⟨p, hp⟩).elim⟩
  refine ⟨ε, hε, fun x y hy => ?_⟩
  let X := mat x.val
  let Y := mat y
  let Z := mat (x.val⁻¹ * y * x.val)
  let e : Fin (m + 1) → ℂ := Pi.single last 1
  let w := X *ᵥ e
  have hs : Xᴴ * J' * X = (1 : ℂ) • J' := by
    rw [one_smul]
    exact distinguished_matrix_unitary D' C' x
  have hw : w = fun i => X i last := by
    rw [show w = X *ᵥ e from rfl, show e = Pi.single last 1 from rfl, mulVec_single_one]
    rfl
  have hselfw : star w ⬝ᵥ (J' *ᵥ w) = -1 := by
    have h := form_self_of_similitude hs e
    rw [one_mul, show e = Pi.single last 1 from rfl, last_basis_pairing,
      Pi.single_eq_same] at h
    exact h
  have hn : 1 ≤ ‖X last last‖ := one_le_norm_distinguished_last D' C' x
  have hnw : ‖X last last‖ ≤ ‖w‖ := by
    rw [hw]
    exact norm_le_pi_norm (fun i => X i last) last
  have ht : 0 < ‖w‖ := zero_lt_one.trans_le (hn.trans hnw)
  have hZX : X * Z = Y * X := by
    dsimp [X, Y, Z]
    rw [← pointMatrices_mul_apply, ← pointMatrices_mul_apply]
    change mat (x.val * (x.val⁻¹ * y * x.val)) = mat (y * x.val)
    rw [← mul_assoc, mul_inv_cancel_left]
  have hconj : star w ⬝ᵥ (J' *ᵥ (Y *ᵥ w)) = -Z last last := by
    have h := form_conj_of_similitude hs hZX e
    rw [one_mul, show e = Pi.single last 1 from rfl, last_basis_pairing] at h
    simpa only [w, e, mulVec_single_one, Matrix.col_apply] using h
  let v := (‖w‖ : ℂ)⁻¹ • w
  have hv : ‖v‖ = 1 := by
    simp [v, norm_smul, _root_.norm_inv, ht.ne']
  have hscale : (‖w‖ : ℂ) • v = w :=
    smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr ht.ne') w
  have hneg : (star v ⬝ᵥ (J' *ᵥ v)).re ≤ 0 := by
    have h := signature_pairing_real_smul ‖w‖ v v
    rw [hscale, hselfw] at h
    have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.one_re, Complex.re_ofReal_mul] at hre
    by_contra! hpos
    linarith [mul_pos (sq_pos_of_pos ht) hpos]
  have hvB : v ∈ B := ⟨mem_sphere_zero_iff_norm.mpr hv, hneg⟩
  have hfmin := hmin (v, y) ⟨hvB, hy⟩
  have hZ : ‖Z last last‖ = ‖w‖ ^ 2 * f (v, y) := by
    have h := signature_pairing_real_smul ‖w‖ v (Y *ᵥ v)
    rw [← mulVec_smul, hscale, hconj] at h
    simpa [f, Y, norm_mul, abs_of_nonneg (sq_nonneg ‖w‖)] using congrArg norm h
  calc
    ε * ‖X last last‖ ^ 2 ≤ ε * ‖w‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnw _) hε.le
    _ ≤ ‖w‖ ^ 2 * f (v, y) := by
      rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_left hfmin (sq_nonneg _)
    _ = _ := hZ.symm

end LastColumn

end Langlands.Shimura.KottwitzReal
