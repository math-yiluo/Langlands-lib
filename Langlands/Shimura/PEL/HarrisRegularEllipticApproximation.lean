import Langlands.Shimura.Unitary.SignatureEllipticEigenbasis
import Langlands.Shimura.PEL.HarrisPseudoCoefficientStableOrbitalReduction
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerLie
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Regular elliptic approximation of elliptic semisimple points of the Harris group -/

noncomputable section

open Algebra NumberField Filter
open scoped Classical TensorProduct Topology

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
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "M" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)
local notation "s" => harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished

/-- Placewise matrices that are unitary for the Harris archimedean involution are the
matrices of a real point of multiplier one. -/
theorem exists_point_of_mul_involution_eq_one (N : M) (hN : N * s N = 1) :
    ∃ x : G, multiplier σ x = 1 ∧ pointMatrices D C x = N := by
  let e := D.realMatrixEquiv C
  have hN' : s N * N = 1 := by
    funext τ
    have h := congrFun hN τ
    simp only [Pi.mul_apply, Pi.one_apply] at h ⊢
    exact mul_eq_one_comm.mp h
  let k : Mˣ := ⟨N, s N, hN, hN'⟩
  let a : Bˣ := Units.map e.symm.toMonoidHom k
  have ha : e (a : B) = N := e.apply_symm_apply _
  let y : (AlgebraInvolution.baseChange σ ℝ).unitary := ⟨a, by
    apply ((AlgebraInvolution.baseChange σ ℝ).mem_unitary_iff a).mpr
    apply e.injective
    rw [map_mul, D.realMatrixEquiv_involution C, ha, map_one]
    exact hN⟩
  exact ⟨(AlgebraInvolution.baseChange σ ℝ).unitaryInclusion y, rfl, ha⟩

/-- The phases `t ↦ exp(i t j)` used to separate equal eigenvalues. -/
private def phase (t : ℝ) (j : Fin n) : ℂ :=
  Complex.exp (((t * (j.val : ℝ) : ℝ) : ℂ) * Complex.I)

private theorem normSq_phase (t : ℝ) (j : Fin n) : Complex.normSq (phase t j) = 1 := by
  rw [Complex.normSq_eq_norm_sq, phase, Complex.norm_exp_ofReal_mul_I, one_pow]

private theorem phase_mul_star (t : ℝ) : phase t * star (phase t) = fun (_ : Fin n) => (1 : ℂ) := by
  funext j
  change phase t j * (starRingEnd ℂ) (phase t j) = 1
  rw [Complex.mul_conj, normSq_phase, Complex.ofReal_one]

private theorem phase_mul_phase_neg (t : ℝ) : phase t * phase (-t) = fun (_ : Fin n) => (1 : ℂ) := by
  funext j
  change phase t j * phase (-t) j = 1
  rw [phase, phase, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    show t * (j.val : ℝ) + -t * (j.val : ℝ) = 0 by ring, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero]

private theorem phase_zero : phase 0 = fun (_ : Fin n) => (1 : ℂ) := by
  funext j
  simp [phase]

private theorem continuous_phase (j : Fin n) : Continuous fun t : ℝ => phase t j := by
  unfold phase
  fun_prop

/-- For nonzero `d`, the entries `d j · exp(i t j)` are pairwise distinct for all small
positive `t`. -/
private theorem eventually_injective_mul_phase (d : Fin n → ℂ) (hd : ∀ j, d j ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective fun j => d j * phase t j := by
  have key : ∀ j k : Fin n, ∀ᶠ t in 𝓝[>] (0 : ℝ), d j * phase t j = d k * phase t k → j = k := by
    intro j k
    by_cases hjk : d j = d k
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      filter_upwards [Ioo_mem_nhdsGT hpos] with t ht heq
      obtain ⟨ht0, ht1⟩ := ht
      rw [hjk] at heq
      have hph := mul_left_cancel₀ (hd k) heq
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hph
      have him := congrArg Complex.im hm
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re,
        Complex.re_ofNat, Complex.im_ofNat, mul_zero, mul_one, sub_zero, zero_mul,
        add_zero] at him
      have hjn : (j.val : ℝ) < n := by exact_mod_cast j.isLt
      have hkn : (k.val : ℝ) < n := by exact_mod_cast k.isLt
      have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
      have hk0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
      have htn : t * ((n : ℝ) + 1) < 1 := by
        rwa [lt_div_iff₀ (by positivity)] at ht1
      have hm0 : m = 0 := by
        by_contra hm0
        rcases lt_or_gt_of_ne hm0 with h | h
        · have h' : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
          nlinarith [Real.pi_gt_three]
        · have h' : (1 : ℝ) ≤ m := by exact_mod_cast h
          nlinarith [Real.pi_gt_three]
      subst hm0
      simp only [Int.cast_zero, zero_mul, add_zero] at him
      have hjk' : (j.val : ℝ) = k.val := mul_left_cancel₀ ht0.ne' him
      exact Fin.ext (by exact_mod_cast hjk')
    · have hc : ContinuousAt (fun t : ℝ => d j * phase t j - d k * phase t k) 0 :=
        ((continuous_const.mul (continuous_phase j)).sub
          (continuous_const.mul (continuous_phase k))).continuousAt
      have h0 : (fun t : ℝ => d j * phase t j - d k * phase t k) 0 ≠ 0 := by
        simp only [phase_zero, mul_one]
        exact sub_ne_zero.mpr hjk
      filter_upwards [nhdsWithin_le_nhds (hc.eventually_ne h0)] with t ht heq
      exact absurd (sub_eq_zero.mpr heq) ht
  filter_upwards [eventually_all.2 fun j => eventually_all.2 fun k => key j k] with t ht j k hjk
  exact ht j k hjk

/-- Every elliptic semisimple point of the Harris group is the limit of a sequence of
regular semisimple elliptic points with the same multiplier. -/
theorem exists_regular_elliptic_tendsto (γ₀ : G) (hss : IsSemisimple D C γ₀)
    (he : IsElliptic D C γ₀) :
    ∃ γ : ℕ → G, (∀ k, IsRegularSemisimple D C (γ k)) ∧ (∀ k, IsElliptic D C (γ k)) ∧
      (∀ k, multiplier σ (γ k) = multiplier σ γ₀) ∧ Tendsto γ atTop (𝓝 γ₀) := by
  classical
  let ν : ℝ := (multiplier σ γ₀ : ℝ)
  have hν : ν ≠ 0 := (multiplier σ γ₀).ne_zero
  have hg : ∀ τ : E →+* ℝ, pointMatrices D C γ₀ τ *
      signatureAdjoint n (if τ = C.distinguished then n - 1 else n) (pointMatrices D C γ₀ τ) =
      algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) ν := fun τ =>
    congrFun (pointMatrices_similitude D C γ₀) τ
  choose U d b hU hd hJ using fun τ =>
    exists_signature_orthonormal_eigenbasis (if τ = C.distinguished then n - 1 else n)
      (pointMatrices D C γ₀ τ) ν hν (hg τ) (hss τ) (he τ)
  have hd0 : ∀ τ j, d τ j ≠ 0 := fun τ j h => hν (by rw [← hd τ j, h, map_zero])
  let P : ℝ → M := fun t τ => (U τ).val * Matrix.diagonal (phase t) * (U τ)⁻¹.val
  have hP : ∀ t, P t * s (P t) = 1 := by
    intro t
    funext τ
    change P t τ * signatureAdjoint n (if τ = C.distinguished then n - 1 else n) (P t τ) = 1
    rw [signatureAdjoint_conj_diagonal _ (U τ) (b τ) (hJ τ), conj_diagonal_mul_conj_diagonal,
      phase_mul_star, Matrix.diagonal_one, Matrix.mul_one, Units.mul_inv]
  have hPneg : ∀ t, P t * P (-t) = 1 := by
    intro t
    funext τ
    change P t τ * P (-t) τ = 1
    rw [conj_diagonal_mul_conj_diagonal, phase_mul_phase_neg, Matrix.diagonal_one,
      Matrix.mul_one, Units.mul_inv]
  have hP0 : P 0 = 1 := by
    funext τ
    change (U τ).val * Matrix.diagonal (phase 0) * (U τ)⁻¹.val = 1
    rw [phase_zero, Matrix.diagonal_one, Matrix.mul_one, Units.mul_inv]
  choose x hxν hxP using fun t => exists_point_of_mul_involution_eq_one D C (P t) (hP t)
  have hmult : ∀ t, multiplier σ (γ₀ * x t) = multiplier σ γ₀ := fun t => by
    rw [map_mul, hxν, mul_one]
  have hmat : ∀ t τ, pointMatrices D C (γ₀ * x t) τ * (U τ).val =
      (U τ).val * Matrix.diagonal (fun j => d τ j * phase t j) := by
    intro t τ
    rw [pointMatrices_mul, hxP, Pi.mul_apply]
    simp only [P, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hU τ, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  have hroots : ∀ t τ, (pointMatrices D C (γ₀ * x t) τ).charpoly.roots =
      Finset.univ.val.map (fun j => d τ j * phase t j) := fun t τ =>
    charpoly_roots_eq_of_mul_eq_diagonal _ (U τ) _ (hmat t τ)
  have hell : ∀ t, IsElliptic D C (γ₀ * x t) := by
    intro t τ z hz
    rw [hroots] at hz
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hz
    rw [Complex.normSq_mul, hd τ j, normSq_phase, mul_one, hmult]
  have hreg : ∀ t, (∀ τ, Function.Injective fun j => d τ j * phase t j) →
      IsRegularSemisimple D C (γ₀ * x t) := by
    intro t hinj τ
    rw [hroots]
    exact Multiset.Nodup.map (hinj τ) Finset.univ.nodup
  -- continuity of the path through the matrix realization
  let Q : ℝ → (M × ℝ)ˣ := fun t =>
    ⟨(P t, 1), (P (-t), 1), by rw [Prod.mk_mul_mk, hPneg, mul_one]; rfl,
      by
        rw [Prod.mk_mul_mk, mul_one]
        exact Prod.ext (by simpa only [neg_neg, Prod.fst_one] using hPneg (-t)) rfl⟩
  have hPc : Continuous P := by
    refine continuous_pi fun τ => ?_
    exact (continuous_const.matrix_mul
      (Continuous.matrix_diagonal (continuous_pi fun j => continuous_phase j))).matrix_mul
      continuous_const
  have hQ : Continuous Q := by
    rw [Units.continuous_iff]
    exact ⟨hPc.prodMk continuous_const, (hPc.comp continuous_neg).prodMk continuous_const⟩
  have hRQ : ∀ t, realPointMatrixUnit D C (γ₀ * x t) = realPointMatrixUnit D C γ₀ * Q t := by
    intro t
    rw [map_mul]
    congr 1
    apply Units.ext
    rw [realPointMatrixUnit_val, hxP, hxν]
    rfl
  have hemb := isClosedEmbedding_realPointMatrixUnit D C
  have hcont : Continuous fun t => γ₀ * x t := by
    rw [hemb.isEmbedding.continuous_iff]
    have : (realPointMatrixUnit D C ∘ fun t => γ₀ * x t) =
        fun t => realPointMatrixUnit D C γ₀ * Q t := funext hRQ
    rw [this]
    exact continuous_const.mul hQ
  have hx0 : γ₀ * x 0 = γ₀ := by
    apply hemb.injective
    rw [hRQ]
    have : Q 0 = 1 := by
      apply Units.ext
      change (P 0, (1 : ℝ)) = 1
      rw [hP0]
      rfl
    rw [this, mul_one]
  -- small positive times give regular points
  have hgood : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ τ, Function.Injective fun j => d τ j * phase t j :=
    eventually_all.2 fun τ => eventually_injective_mul_phase (d τ) (hd0 τ)
  have hseq : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => Set.mem_Ioi.2 (by positivity)⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hseq.eventually hgood)
  refine ⟨fun k => γ₀ * x (1 / (((k + N : ℕ) : ℝ) + 1)), fun k => hreg _ (hN _ (by omega)),
    fun k => hell _, fun k => hmult _, ?_⟩
  have h1 : Tendsto (fun k : ℕ => 1 / (((k + N : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat N)
  have h2 := (hcont.tendsto 0).comp h1
  rw [hx0] at h2
  exact h2

end Langlands.Shimura.KottwitzReal
