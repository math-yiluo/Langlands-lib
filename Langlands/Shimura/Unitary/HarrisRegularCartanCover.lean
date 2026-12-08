import Langlands.Shimura.Unitary.HarrisRankOneSplitFrame
import Langlands.Shimura.Unitary.HarrisSplitWeylImageBound
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! # The elliptic and split Cartan images cover the regular Harris unitary set -/

noncomputable section

open Set Matrix Langlands.JacquetLanglands Langlands.Algebra.RankOneMatrix

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura

open private boost_eq_witt witt_shared_phase_diagonal from
  Langlands.Shimura.Unitary.HarrisSplitCartanNormalForm

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "G" => HarrisUnitaryGroup n I d
local notation "A" => Matrix (Fin n) (Fin n) ℂ
local notation "v" => harrisUnitaryMatrix (n := n) (I := I) (d := d)
local notation "p" j => (if j = d then n - 1 else n)

omit [Fintype I] in
private theorem factor_unitary (g : G) (j : I) :
    v g j * signatureAdjoint n (p j) (v g j) = 1 :=
  congrFun (((harrisArchimedeanInvolution n I d).mem_unitary_iff _).mp g.property) j

omit [Fintype I] in
private theorem factor_semisimple {g : G} (hg : g ∈ harrisUnitaryRegularSet n I d) (j : I) :
    Module.End.IsSemisimple (v g j).toLin' := by
  have hsep : (v g j).charpoly.Separable := hg j
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree
  simpa only [Matrix.charpoly_toLin'] using LinearMap.aeval_self_charpoly (v g j).toLin'

open scoped Matrix.Norms.L2Operator in
omit [Fintype I] in
private theorem factor_elliptic_of_ne (g : G) {j : I} (hj : j ≠ d) :
    ∀ z ∈ (v g j).charpoly.roots, Complex.normSq z = 1 := by
  intro z hz
  have hstar : v g j * star (v g j) = 1 := by
    simpa [hj, signatureAdjoint_eq, signatureMatrix, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_one] using factor_unitary g j
  have hu : v g j ∈ unitary A :=
    (isUnit_harrisUnitaryComponent g j).mem_unitary_iff_mul_star_self.mpr hstar
  have hn := spectrum.norm_eq_one_of_unitary hu
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hz))
  rw [← Complex.sq_norm, hn, one_pow]

omit [Fintype I] in
private theorem elliptic_frame {g : G} (hg : g ∈ harrisUnitaryRegularSet n I d) (j : I)
    (hell : ∀ z ∈ (v g j).charpoly.roots, Complex.normSq z = 1) :
    ∃ (q : signatureUnitary n (p j)) (z : Fin n → ℂ),
      v g j * q.val.val = q.val.val * diagonal z ∧ ∀ i, ‖z i‖ = 1 := by
  have hr : n ≤ (p j) + 1 := by split <;> omega
  obtain ⟨q, z, hq, hz⟩ := signatureEllipticStandardFrame (n := n) (p j) hr
    (v g j) 1 one_ne_zero (by simpa using factor_unitary g j) (factor_semisimple hg j) hell
  refine ⟨q, z, hq, fun i => ?_⟩
  have hi := hz i
  rw [← Complex.sq_norm] at hi
  nlinarith [norm_nonneg (z i)]

private def frameProduct (q : ∀ j : I, signatureUnitary n (p j)) : G :=
  ⟨ContinuousMulEquiv.piUnits.symm fun j => (q j).val,
    ((harrisArchimedeanInvolution n I d).mem_unitary_iff _).mpr <| funext fun j =>
      ((signatureAdjoint n (p j)).mem_unitary_iff _).mp (q j).property⟩

omit [Fintype I] in
private theorem conjugation_of_components (g T : G)
    (q : ∀ j : I, signatureUnitary n (p j))
    (h : ∀ j, v g j * (q j).val.val = (q j).val.val * v T j) :
    g = (frameProduct q)⁻¹⁻¹ * T * (frameProduct q)⁻¹ := by
  have he : g * frameProduct q = frameProduct q * T := by
    apply Subtype.ext
    apply Units.ext
    exact funext h
  calc
    g = (g * frameProduct q) * (frameProduct q)⁻¹ := by group
    _ = _ := by rw [he, inv_inv]

private theorem exp_arg_of_norm_one {z : ℂ} (h : ‖z‖ = 1) :
    Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
  simpa only [h, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z

private theorem arg_mem_angle (z : ℂ) : Complex.arg z ∈ Ioo (-(2 * Real.pi)) (2 * Real.pi) :=
  ⟨by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos],
    by linarith [Complex.arg_le_pi z, Real.pi_pos]⟩

omit [Fintype I] in
private theorem regular_of_conj_eq {g T q : G} (hg : g ∈ harrisUnitaryRegularSet n I d)
    (h : g = q⁻¹ * T * q) : T ∈ harrisUnitaryRegularSet n I d := by
  have he : T = q * g * q⁻¹ := by rw [h]; group
  intro j
  have hcomp : harrisUnitaryComponentUnit T j =
      harrisUnitaryComponentUnit q j * harrisUnitaryComponentUnit g j *
        (harrisUnitaryComponentUnit q j)⁻¹ := by
    rw [he]
    apply Units.ext
    rfl
  rw [hcomp]
  simpa only [inv_inv] using Langlands.BaseChange.isRegularSemisimple_conj (hg j)
    (harrisUnitaryComponentUnit q j)⁻¹

private theorem mem_elliptic_image {r : ℕ} {g : HarrisUnitaryGroup (r + 1) I d}
    (hg : g ∈ harrisUnitaryRegularSet (r + 1) I d)
    (hd : ∀ z ∈ (harrisUnitaryMatrix g d).charpoly.roots, Complex.normSq z = 1) :
    g ∈ harrisEllipticRegularImage r I d := by
  have hell (j : I) : ∀ z ∈ (harrisUnitaryMatrix g j).charpoly.roots, Complex.normSq z = 1 := by
    by_cases hj : j = d
    · simpa only [hj] using hd
    · exact factor_elliptic_of_ne g hj
  choose q z hq hz using fun j => elliptic_frame hg j (hell j)
  let a (j : I) (i : Fin (r + 1)) := Complex.arg (z j i)
  let T := harrisEllipticCartan (r + 1) I d a
  have hT (j : I) : harrisUnitaryMatrix T j = diagonal (z j) := by
    dsimp [T]
    rw [harrisEllipticCartan_matrix]
    exact congrArg diagonal (funext fun i => exp_arg_of_norm_one (hz j i))
  have he := conjugation_of_components g T q (fun j => (hq j).trans (congrArg ((q j).val.val * ·) (hT j).symm))
  refine ⟨((frameProduct q)⁻¹, a), ⟨mem_univ _, ?_⟩, he.symm⟩
  exact ⟨fun j i => arg_mem_angle (z j i), regular_of_conj_eq hg he⟩

section Split

variable {r : ℕ}
local notation "N" => (r + 2)
local notation "first" => (0 : Fin N)
local notation "last" => Fin.last (r + 1)
local notation "W" => wittConjugation (harrisWitt_indices_ne r)
local notation "τ" => harrisSplitCartan r I d
local notation "P" => harrisSplitCartanPhases (r := r) d

private theorem split_cartan_matches_spectrum (z : Fin N → ℂ)
    (h₀ : 1 < ‖z first‖) (hpair : star (z first) * z last = 1)
    (hz : ∀ i, i ≠ first → i ≠ last → ‖z i‖ = 1)
    (a : I → Fin N → ℝ)
    (ha₀ : a d first = Real.log ‖z first‖)
    (ha : ∀ i, i ≠ first → a d i = Complex.arg (z i)) :
    harrisUnitaryMatrix (τ a) d = W (diagonal z) := by
  let t := Real.log ‖z first‖
  let c := z first / (‖z first‖ : ℂ)
  have hn : 0 < ‖z first‖ := zero_lt_one.trans h₀
  have hc : ‖c‖ = 1 := by simp [c, Complex.norm_real, hn.ne']
  have hR : (‖z first‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hfirst : z first = (‖z first‖ : ℂ) * c := by
    exact (mul_div_cancel₀ _ hR).symm
  have hlast : z last = (↑(‖z first‖⁻¹) : ℂ) * c := by
    have hs : star c * c = 1 := (star_mul_self_eq_iff c 1).2 (by simp [← Complex.sq_norm, hc])
    have hz0 : z first ≠ 0 := norm_ne_zero_iff.mp hn.ne'
    have hstar : star (z first) = star c * (‖z first‖ : ℂ) := by
      calc
        star (z first) = star ((‖z first‖ : ℂ) * c) := congrArg star hfirst
        _ = _ := by rw [star_mul, Complex.star_def, Complex.conj_ofReal]
    apply mul_left_cancel₀ (a := star (z first)) (by simpa using hz0)
    rw [hpair, hstar, Complex.ofReal_inv]
    calc
      _ = star c * c := hs.symm
      _ = _ := by field_simp
  have ha_last : Complex.exp ((a d last : ℂ) * Complex.I) = c := by
    rw [ha last (harrisWitt_indices_ne r).symm]
    have he := Complex.norm_mul_exp_arg_mul_I (z last)
    rw [hlast] at he ⊢
    rw [norm_mul, hc, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)] at he
    exact mul_left_cancel₀ (by exact_mod_cast inv_ne_zero hn.ne') he
  let y (i : Fin N) := Complex.exp ((P a d i : ℂ) * Complex.I)
  have hy₀ : y first = c := by simpa [y, harrisSplitCartanPhases_apply] using ha_last
  have hy₁ : y last = c := by
    simpa [y, harrisSplitCartanPhases_apply, (harrisWitt_indices_ne r).symm] using ha_last
  rw [harrisSplitCartan_eq_boost_mul_elliptic]
  change harrisUnitaryMatrix (harrisBallBoost I d r (a d first)) d *
    harrisUnitaryMatrix (harrisEllipticCartan N I d (P a)) d = _
  rw [ha₀, boost_eq_witt, harrisEllipticCartan_matrix]
  change _ * diagonal y = _
  rw [← witt_shared_phase_diagonal y (hy₀.trans hy₁.symm), ← map_mul, diagonal_mul_diagonal]
  congr 2
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [hy₁, Real.exp_neg, Real.exp_log hn, hlast]
  · refine Fin.cases ?_ (fun k => ?_) j
    · change (Real.exp t : ℂ) * y first = z first
      rw [hy₀, Real.exp_log hn, ← hfirst]
    · have hne : (k.succ.castSucc : Fin N) ≠ first := by simp [Fin.ext_iff]
      simp only [Fin.snoc_castSucc, Fin.cons_succ, one_mul]
      change y k.succ.castSucc = z k.succ.castSucc
      dsimp [y]
      rw [harrisSplitCartanPhases_apply, ite_eq_right (fun h => hne h.2)]
      change Complex.exp ((a d k.succ.castSucc : ℂ) * Complex.I) = z k.succ.castSucc
      rw [ha _ hne]
      exact exp_arg_of_norm_one (hz _ hne (Fin.castSucc_ne_last _))

private theorem mem_split_image {g : HarrisUnitaryGroup N I d}
    (hg : g ∈ harrisUnitaryRegularSet N I d)
    (hd : ∃ z ∈ (harrisUnitaryMatrix g d).charpoly.roots, Complex.normSq z ≠ 1) :
    g ∈ harrisSplitRegularImage r I d := by
  have hform := harrisUnitaryMatrix_preserves_signature (r := r + 1) g
  obtain ⟨q₀, z₀, hq₀, h₀, hpair, hz₀⟩ := harrisRankOneSplitFrame (r := r)
    (harrisUnitaryMatrix g d) (by simpa only [Matrix.star_eq_conjTranspose] using hform)
    (factor_semisimple hg d) hd
  have hframes (j : I) : ∃ (q : signatureUnitary N (if j = d then N - 1 else N)) (z : Fin N → ℂ),
      harrisUnitaryMatrix g j * q.val.val = q.val.val *
        (if j = d then W (diagonal z) else diagonal z) ∧
      (if j = d then z = z₀ else ∀ i, ‖z i‖ = 1) := by
    by_cases hj : j = d
    · subst j
      have hsig : (if d = d then N - 1 else N) = r + 1 := by simp
      let q' : signatureUnitary N (if d = d then N - 1 else N) :=
        ⟨q₀.val, by rw [hsig]; exact q₀.property⟩
      exact ⟨q', z₀, by simpa only [ite_eq_left rfl, ite_true] using hq₀, by simp⟩
    · simpa only [ite_eq_right hj] using elliptic_frame hg j (factor_elliptic_of_ne g hj)
  choose q z hq hz using hframes
  have hzd : z d = z₀ := by simpa using hz d
  let a (j : I) (i : Fin N) := if j = d ∧ i = first then Real.log ‖z₀ first‖ else Complex.arg (z j i)
  have ha₀ : a d first = Real.log ‖z₀ first‖ := by simp [a]
  have ha (i : Fin N) (hi : i ≠ first) : a d i = Complex.arg (z₀ i) := by simp [a, hi, hzd]
  have hT (j : I) : harrisUnitaryMatrix (τ a) j =
      if j = d then W (diagonal (z j)) else diagonal (z j) := by
    by_cases hj : j = d
    · subst j
      rw [ite_eq_left rfl, hzd]
      exact split_cartan_matches_spectrum z₀ h₀ hpair hz₀ a ha₀ ha
    · rw [ite_eq_right hj, harrisSplitCartan_eq_boost_mul_elliptic]
      change harrisUnitaryMatrix (harrisBallBoost I d r (a d first)) j *
        harrisUnitaryMatrix (harrisEllipticCartan N I d (P a)) j = _
      rw [harrisBallBoost_matrix_of_ne _ j hj, one_mul, harrisEllipticCartan_matrix]
      exact congrArg diagonal (funext fun i => by
        simpa [harrisSplitCartanPhases_apply, a, hj] using
          exp_arg_of_norm_one ((by simpa only [ite_eq_right hj] using hz j : ∀ i, ‖z j i‖ = 1) i))
  have he := conjugation_of_components g (τ a) q (fun j => (hq j).trans (congrArg ((q j).val.val * ·) (hT j).symm))
  refine ⟨((frameProduct q)⁻¹, a), ⟨mem_univ _, ?_⟩, he.symm⟩
  refine ⟨fun j i => ?_, regular_of_conj_eq hg he⟩
  by_cases h : j = d ∧ i = first
  · simpa [a, h] using Real.log_pos h₀
  · simpa [a, h] using arg_mem_angle (z j i)

/-- The two regular Cartan images contain every regular point in signature `(r+1, 1)`. -/
def HarrisRegularCartanCoverStatement : Prop :=
  harrisUnitaryRegularSet N I d ⊆ harrisEllipticRegularImage (r + 1) I d ∪ harrisSplitRegularImage r I d

theorem harrisRegularCartanCover : HarrisRegularCartanCoverStatement (r := r) (I := I) (d := d) := by
  intro g hg
  by_cases h : ∀ z ∈ (harrisUnitaryMatrix g d).charpoly.roots, Complex.normSq z = 1
  · exact Or.inl (mem_elliptic_image hg h)
  · push Not at h
    exact Or.inr (mem_split_image hg h)

end Split

end Langlands.Shimura
