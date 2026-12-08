import Langlands.BaseChange.CharacterDiscriminantCentralTranslation
import Langlands.Shimura.Unitary.HarrisSplitCartanCoordinates
import Langlands.Shimura.Unitary.HarrisSplitOrbitalBall
import Langlands.Shimura.Unitary.HarrisWeylDeterminant
import Langlands.Shimura.Unitary.HarrisWeylEigenvalueGaps
import Batteries.Tactic.OpenPrivate

/-! # The signature and eigenvalue matrices of the Harris split Cartan -/

noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Algebra.RankOneMatrix Langlands.BaseChange Langlands.GeneralLinear
open private witt_diagonal from Langlands.Shimura.Unitary.HarrisBallCartan
open private expUnit from Langlands.Shimura.Unitary.HarrisWeylEigenvalueGaps

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "N" => (r + 2)
local notation "first" => (0 : Fin N)
local notation "last" => Fin.last (r + 1)
local notation "A" => Matrix (Fin N) (Fin N) ℂ
local notation "E" => (I → Fin N → ℝ)
local notation "W" => wittConjugation (harrisWitt_indices_ne r)
local notation "τ" => harrisSplitCartan r I d
local notation "P" => harrisSplitCartanPhases (r := r) d
local notation "v" => harrisUnitaryMatrix (n := r + 2) (I := I) (d := d)

/-- The basis-change matrix from Witt coordinates to signature coordinates. -/
def harrisWittMatrixUnit (r : ℕ) : GeneralLinear (r + 2) ℂ :=
  Units.map Matrix.toLinAlgEquiv'.symm.toMonoidHom
    (LinearMap.GeneralLinearGroup.ofLinearEquiv (wittBasis (harrisWitt_indices_ne r)))

theorem harrisWittConjugation_eq (a : A) :
    W a = (harrisWittMatrixUnit r : A) * a * (↑((harrisWittMatrixUnit r)⁻¹) : A) := by
  let b := wittBasis (harrisWitt_indices_ne r)
  have hv : Matrix.toLinAlgEquiv' (harrisWittMatrixUnit r : A) = b.toLinearMap :=
    Matrix.toLinAlgEquiv'.apply_symm_apply _
  have hi : Matrix.toLinAlgEquiv' (↑((harrisWittMatrixUnit r)⁻¹) : A) = b.symm.toLinearMap :=
    Matrix.toLinAlgEquiv'.apply_symm_apply _
  apply Matrix.toLinAlgEquiv'.injective
  have hW : Matrix.toLinAlgEquiv' (W a) = b.conjAlgEquiv ℂ (Matrix.toLinAlgEquiv' a) :=
    Matrix.toLinAlgEquiv'.apply_symm_apply _
  rw [hW, map_mul, map_mul, hv, hi, LinearEquiv.conjAlgEquiv_apply]
  rfl

private theorem witt_snoc_cons_diagonal (u : Fin r → ℂ) (x y : ℂ) :
    W (diagonal (Fin.snoc (Fin.cons x u) y)) =
      diagonal (Fin.snoc (Fin.cons ((x + y) / 2) u) ((x + y) / 2)) +
        (Matrix.single first last ((x - y) / 2) + Matrix.single last first ((x - y) / 2)) := by
  let z : Fin N → ℂ := Fin.snoc (Fin.cons x u) y
  have h₀ : z first = x := by
    change z (Fin.castSucc (0 : Fin (r + 1))) = x
    simp [z]
  have h₁ : z last = y := by simp [z]
  change W (diagonal z) = _
  rw [witt_diagonal, h₀, h₁]
  congr 1
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · have h₀' : (k.succ.castSucc : Fin N) ≠ first := by simp [Fin.ext_iff]
      rw [ite_eq_right (not_or.mpr ⟨h₀', Fin.castSucc_ne_last _⟩)]
      simp only [z, Fin.snoc_castSucc, Fin.cons_succ]

private theorem witt_shared_phase_diagonal (z : Fin N → ℂ) (hz : z first = z last) :
    W (diagonal z) = diagonal z := by
  rw [witt_diagonal]
  simp only [hz, sub_self, zero_div, Matrix.single_zero, add_zero]
  congr 1
  funext i
  by_cases hi : i = first ∨ i = last
  · rcases hi with he | he <;> subst i <;> simp [hz, add_div]
  · simp [hi]

private theorem cosh_sinh_pair (t : ℝ) :
    (((Real.exp t : ℂ) + (Real.exp (-t) : ℂ)) / 2 = (Real.cosh t : ℂ)) ∧
      (((Real.exp t : ℂ) - (Real.exp (-t) : ℂ)) / 2 = (Real.sinh t : ℂ)) := by
  constructor
  · rw [Real.cosh_eq]
    push_cast
    rfl
  · rw [Real.sinh_eq]
    push_cast
    rfl

/-- The split normal matrix is diagonalized by the Witt basis. -/
theorem harrisSplitBallNormalMatrix_eq_witt (u : Fin r → ℂ) (t : ℝ) :
    harrisSplitBallNormalMatrix u t = W (diagonal
      (Fin.snoc (Fin.cons (Real.exp t : ℂ) u) (Real.exp (-t) : ℂ))) := by
  rw [witt_snoc_cons_diagonal, (cosh_sinh_pair t).1, (cosh_sinh_pair t).2]
  rfl

private theorem boost_eq_witt (t : ℝ) :
    v (harrisBallBoost I d r t) d = W (diagonal
      (Fin.snoc (Fin.cons (Real.exp t : ℂ) (fun _ : Fin r => 1)) (Real.exp (-t) : ℂ))) := by
  rw [witt_snoc_cons_diagonal, (cosh_sinh_pair t).1, (cosh_sinh_pair t).2,
    harrisBallBoost_matrix_distinguished]
  congr 1
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · have h₀' : (k.succ.castSucc : Fin N) ≠ first := by simp [Fin.ext_iff]
      rw [ite_eq_right (not_or.mpr ⟨h₀', Fin.castSucc_ne_last _⟩)]
      simp only [Fin.snoc_castSucc, Fin.cons_succ]

private theorem splitEigenvalues_val (u : Fin r → ℂˣ) (t : ℝ) :
    (fun i => (harrisSplitCartanEigenvalues u t i : ℂ)) =
      Fin.snoc (Fin.cons (Real.exp t : ℂ) (fun i => (u i : ℂ))) (Real.exp (-t) : ℂ) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [harrisSplitCartanEigenvalues, expUnit]
  · simp only [harrisSplitCartanEigenvalues, Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [expUnit]

/-- After removal of the shared phase the split Cartan point has the standard
boost matrix and the independent compact phases in the Witt middle block. -/
theorem exists_harrisSplitCartan_normal_form (θ : E) :
    ∃ (c : ℂˣ) (u : Fin r → ℂˣ), ‖(c : ℂ)‖ = 1 ∧ (∀ i, ‖(u i : ℂ)‖ = 1) ∧
      v (τ θ) d = (c : ℂ) • harrisSplitBallNormalMatrix (fun i => (u i : ℂ)) (θ d first) ∧
      harrisUnitaryComponentUnit (τ θ) d = GeneralLinear.scalar c *
        (harrisWittMatrixUnit r * Iwasawa.diagonalUnits (harrisSplitCartanEigenvalues u (θ d first)) *
          (harrisWittMatrixUnit r)⁻¹) := by
  let z (i : Fin N) : ℂˣ := Units.mk0 _ (Complex.exp_ne_zero ((P θ d i : ℂ) * Complex.I))
  let c := z last
  let u (i : Fin r) := z i.succ.castSucc / c
  let t := θ d first
  have hz (i : Fin N) : ‖(z i : ℂ)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hc : ‖(c : ℂ)‖ = 1 := hz last
  have hpair : (z first : ℂ) = (z last : ℂ) := by
    simp [z, harrisSplitCartanPhases_apply, (harrisWitt_indices_ne r).symm]
  have hu (i : Fin r) : ‖(u i : ℂ)‖ = 1 := by
    change ‖(z i.succ.castSucc : ℂ) / (c : ℂ)‖ = 1
    simp [hz, hc]
  let w : Fin N → ℂ := Fin.snoc (Fin.cons (Real.exp t : ℂ) (fun _ : Fin r => 1)) (Real.exp (-t) : ℂ)
  have hval : (fun i => w i * (z i : ℂ)) = (c : ℂ) • (fun i => (harrisSplitCartanEigenvalues u t i : ℂ)) := by
    rw [splitEigenvalues_val]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [w, c, mul_comm]
    · simp only [w, Fin.snoc_castSucc]
      refine Fin.cases ?_ (fun k => ?_) j
      · change (Real.exp t : ℂ) * (z first : ℂ) = (c : ℂ) * (Real.exp t : ℂ)
        rw [hpair, mul_comm]
      · simp only [Pi.smul_apply, Fin.snoc_castSucc, Fin.cons_succ]
        change (1 : ℂ) * (z k.succ.castSucc : ℂ) = (c : ℂ) * ((z k.succ.castSucc : ℂ) / (c : ℂ))
        rw [one_mul, mul_comm, div_mul_cancel₀ _ (Units.ne_zero c)]
  have ha : v (τ θ) d = (c : ℂ) • harrisSplitBallNormalMatrix (fun i => (u i : ℂ)) t := by
    rw [harrisSplitCartan_eq_boost_mul_elliptic]
    change v (harrisBallBoost I d r t) d * v (harrisEllipticCartan N I d (P θ)) d = _
    rw [harrisEllipticCartan_matrix]
    change v (harrisBallBoost I d r t) d * diagonal (fun i => (z i : ℂ)) = _
    rw [boost_eq_witt, ← witt_shared_phase_diagonal (fun i => (z i : ℂ)) hpair, ← map_mul,
      diagonal_mul_diagonal]
    change W (diagonal (fun i => w i * (z i : ℂ))) = _
    rw [hval, diagonal_smul, map_smul, splitEigenvalues_val, ← harrisSplitBallNormalMatrix_eq_witt]
  refine ⟨c, u, hc, hu, ha, ?_⟩
  apply Units.ext
  change v (τ θ) d = _
  rw [ha, harrisSplitBallNormalMatrix_eq_witt, ← splitEigenvalues_val, harrisWittConjugation_eq]
  change (c : ℂ) • _ = Matrix.scalar (Fin N) (c : ℂ) * _
  simp only [Units.val_mul, Iwasawa.diagonalUnits_val]
  ext i j
  rw [Matrix.smul_apply, Matrix.scalar_apply, Matrix.diagonal_mul, smul_eq_mul]

/-- The split weight at the distinguished place factors into the two split
root terms and the compact phase gaps. -/
def HarrisSplitCartanNormalFormStatement : Prop :=
  ∀ θ : E, 0 ≤ θ d first → ∃ u : Fin r → ℂ, (∀ i, ‖u i‖ = 1) ∧
    (∃ c : ℂ, ‖c‖ = 1 ∧ v (τ θ) d = c • harrisSplitBallNormalMatrix u (θ d first)) ∧
    Real.sqrt ‖weylDiscriminant (harrisUnitaryComponentUnit (τ θ) d)‖ =
      (2 * Real.sinh (θ d first)) * (∏ i, 2 * (Real.cosh (θ d first) - (u i).re)) *
        harrisCompactPhaseGapProduct u

theorem harrisSplitCartanNormalForm : HarrisSplitCartanNormalFormStatement (r := r) (I := I) (d := d) := by
  intro θ ht
  obtain ⟨c, u, hc, hu, hv, hU⟩ := exists_harrisSplitCartan_normal_form θ
  refine ⟨fun i => u i, hu, ⟨c, hc, hv⟩, ?_⟩
  rw [hU]
  change Real.sqrt ‖weylDiscriminant ((GeneralLinear.scalarToCenter c).val * _)‖ = _
  rw [weylDiscriminant_center_mul, weylDiscriminant_conj]
  exact harrisSplitWeylEigenvalueGaps r u (θ d first) hu ht

end Langlands.Shimura
