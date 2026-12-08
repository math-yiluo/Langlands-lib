import Langlands.Shimura.Unitary.HarrisBallCartan
import Langlands.Shimura.Unitary.HarrisEllipticCartanCoordinates
import Batteries.Tactic.OpenPrivate

/-! # Split Cartan coordinates in the rank-one Harris unitary group -/

noncomputable section

open Matrix NormedSpace
open scoped Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.LinearLieGroup
open private splitMatrix from Langlands.Shimura.Unitary.HarrisBallCartan

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "N" => (r + 2)
local notation "a₀" => (0 : Fin N)
local notation "a₁" => (Fin.last (r + 1))
local notation "E" => (I → Fin N → ℝ)
local notation "A" => Matrix (Fin N) (Fin N) ℂ
local notation "M" => (I → A)
local notation "G" => HarrisUnitaryGroup N I d
local notation "S" => HarrisUnitaryLieModel N I d
local notation "X" => harrisBallSplitGenerator I d r
local notation "Ue" => harrisEllipticCartanLie N I d
local notation "expG" => harrisUnitaryExp N I d
local notation "v" => harrisUnitaryMatrix (n := r + 2) (I := I) (d := d)

variable (d) in
/-- The diagonal phases share the last angle in the first and last distinguished rows. -/
def harrisSplitCartanPhases : E →ₗ[ℝ] E where
  toFun θ j i := if j = d ∧ i = a₀ then θ j a₁ else θ j i
  map_add' θ φ := by
    funext j i
    by_cases h : j = d ∧ i = a₀ <;> simp [h]
  map_smul' t θ := by
    funext j i
    by_cases h : j = d ∧ i = a₀ <;> simp [h]

local notation "P" => harrisSplitCartanPhases (r := r) d

omit [Fintype I] in
/-- Evaluating the shared-phase coordinates changes only the first entry at the distinguished place. -/
theorem harrisSplitCartanPhases_apply (θ : E) (j : I) (i : Fin N) :
    P θ j i = if j = d ∧ i = a₀ then θ j a₁ else θ j i := rfl

variable (r I d) in
/-- The first coordinate at the distinguished place is the real split parameter.
The other coordinates are imaginary diagonal parameters. -/
def harrisSplitCartanLie : E →ₗ[ℝ] S :=
  (Ue).comp P +
    ((LinearMap.proj a₀ : (Fin N → ℝ) →ₗ[ℝ] ℝ).comp (LinearMap.proj d : E →ₗ[ℝ] _)).smulRight X

local notation "U" => harrisSplitCartanLie r I d

private theorem harrisBallSplitGenerator_matrix (j : I) :
    (X : M) j = if j = d then splitMatrix r else 0 := by
  change (Pi.single d (splitMatrix r) : M) j = _
  by_cases hj : j = d
  · subst j
    simp
  · simp [hj]

/-- The tangent matrix is the phase diagonal plus the scaled split generator. -/
theorem harrisSplitCartanLie_matrix (θ : E) (j : I) :
    (U θ : M) j = diagonal (fun i => (P θ j i : ℂ) * Complex.I) +
      θ d a₀ • (if j = d then splitMatrix r else 0) := by
  change (Ue (P θ) : M) j + θ d a₀ • (X : M) j = _
  rw [harrisEllipticCartanLie_matrix, harrisBallSplitGenerator_matrix]

private theorem sharedDiagonal_commute_split (z : Fin N → ℂ) (hz : z a₀ = z a₁) :
    Commute (diagonal z) (splitMatrix r) := by
  change diagonal z * splitMatrix r = splitMatrix r * diagonal z
  ext i j
  simp only [diagonal_mul, mul_diagonal, splitMatrix, Matrix.add_apply, single_apply]
  by_cases h₁ : a₀ = i ∧ a₁ = j
  · obtain ⟨rfl, rfl⟩ := h₁
    simp [hz, harrisWitt_indices_ne r, (harrisWitt_indices_ne r).symm]
  by_cases h₂ : a₁ = i ∧ a₀ = j
  · obtain ⟨rfl, rfl⟩ := h₂
    simp [hz, harrisWitt_indices_ne r, (harrisWitt_indices_ne r).symm]
  · simp [h₁, h₂]

private theorem phaseLie_commute_boost (θ : E) : Commute (Ue (P θ) : M) (X : M) := by
  apply Commute.pi
  intro j
  rw [harrisEllipticCartanLie_matrix, harrisBallSplitGenerator_matrix]
  by_cases hj : j = d
  · subst j
    rw [ite_eq_left rfl]
    apply sharedDiagonal_commute_split
    simp [harrisSplitCartanPhases_apply, (harrisWitt_indices_ne r).symm]
  · rw [ite_eq_right hj]
    exact Commute.zero_right _

/-- The split Cartan Lie generators commute. -/
theorem harrisSplitCartanLie_commute (θ φ : E) : Commute (U θ : M) (U φ : M) := by
  change Commute ((Ue (P θ) : M) + θ d a₀ • (X : M))
    ((Ue (P φ) : M) + φ d a₀ • (X : M))
  exact ((harrisEllipticCartanLie_commute (P θ) (P φ)).add_right
    ((phaseLie_commute_boost θ).smul_right (φ d a₀))).add_left
    (((phaseLie_commute_boost φ).symm.smul_left (θ d a₀)).add_right
      (((Commute.refl (X : M)).smul_left (θ d a₀)).smul_right (φ d a₀)))

/-- The off-diagonal split entry and the diagonal phases recover every parameter. -/
theorem harrisSplitCartanLie_injective : Function.Injective U := by
  intro θ φ h
  have h₀ := congrArg (fun x : S => (x : M) d a₀ a₁) h
  have hab := harrisWitt_indices_ne r
  change (U θ : M) d a₀ a₁ = (U φ : M) d a₀ a₁ at h₀
  have ho (ξ : E) : (U ξ : M) d a₀ a₁ = (ξ d a₀ : ℂ) := by
    rw [harrisSplitCartanLie_matrix, ite_eq_left rfl, Matrix.add_apply, diagonal_apply_ne _ hab,
      zero_add, Matrix.smul_apply, splitMatrix, Matrix.add_apply, single_apply_same,
      single_apply_of_row_ne hab.symm, add_zero, Complex.real_smul, mul_one]
  rw [ho, ho] at h₀
  funext j i
  by_cases hj : j = d ∧ i = a₀
  · obtain ⟨rfl, rfl⟩ := hj
    exact Complex.ofReal_injective h₀
  have hji := congrArg (fun x : S => (x : M) j i i) h
  change (U θ : M) j i i = (U φ : M) j i i at hji
  have hz : (if j = d then splitMatrix r else (0 : A)) i i = 0 := by
    by_cases he : j = d
    · rw [ite_eq_left he]
      simp only [splitMatrix, Matrix.add_apply, single_apply]
      by_cases hia : a₀ = i <;> by_cases hib : a₁ = i
      · exact (hab (hia.trans hib.symm)).elim
      · simp [hia, hib]
      · simp [hia, hib]
      · simp [hia, hib]
    · simp [he]
  rw [harrisSplitCartanLie_matrix, harrisSplitCartanLie_matrix] at hji
  simp only [Matrix.add_apply, diagonal_apply_eq, Matrix.smul_apply, hz, smul_zero, add_zero,
    harrisSplitCartanPhases_apply, ite_eq_right hj] at hji
  exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hji)

variable (r I d) in
/-- The split Cartan parametrization is the exponential of its commuting Lie generators. -/
def harrisSplitCartan (θ : E) : G := expG (U θ)

local notation "τ" => harrisSplitCartan r I d

theorem harrisSplitCartan_add (θ φ : E) : τ (θ + φ) = τ θ * τ φ := by
  unfold harrisSplitCartan
  rw [map_add, harrisUnitaryExp_add_of_commute _ _ (harrisSplitCartanLie_commute θ φ)]

theorem continuous_harrisSplitCartan : Continuous (τ : E → G) :=
  continuous_harrisUnitaryExp.comp (U).continuous_of_finiteDimensional

theorem harrisSplitCartan_commute_lie (θ φ : E) : Commute (v (τ θ)) (U φ : M) := by
  change Commute (exp (U θ : M)) (U φ : M)
  exact (harrisSplitCartanLie_commute θ φ).exp_left

/-- The split point factors into the boost and the shared-phase diagonal. -/
theorem harrisSplitCartan_eq_boost_mul_elliptic (θ : E) :
    τ θ = harrisBallBoost I d r (θ d a₀) * harrisEllipticCartan N I d (P θ) := by
  change expG (Ue (P θ) + θ d a₀ • X) = expG (θ d a₀ • X) * expG (Ue (P θ))
  rw [add_comm (Ue (P θ)) (θ d a₀ • X), harrisUnitaryExp_add_of_commute _ _]
  exact (phaseLie_commute_boost θ).symm.smul_left (θ d a₀)

theorem harrisBallBoost_matrix_of_ne (t : ℝ) (j : I) (hj : j ≠ d) :
    v (harrisBallBoost I d r t) j = 1 := by
  rw [harrisBallBoost, harrisUnitaryMatrix_exp]
  change exp (t • (X : M)) j = 1
  refine (@Pi.coe_exp I (fun _ : I => A) _ _ _ (fun _ => FiniteDimensional.complete ℂ A)
    (t • (X : M)) j).trans ?_
  change exp (t • (X : M) j) = 1
  rw [harrisBallSplitGenerator_matrix, ite_eq_right hj, smul_zero, exp_zero]

/-- The real split and phase directions are independent and commute, and
their exponential turns addition into multiplication. -/
def HarrisSplitCartanCoordinatesStatement : Prop :=
  Function.Injective U ∧ (∀ θ φ, Commute (U θ : M) (U φ : M)) ∧
    ∀ θ φ, τ (θ + φ) = τ θ * τ φ

theorem harrisSplitCartanCoordinates :
    HarrisSplitCartanCoordinatesStatement (r := r) (I := I) (d := d) :=
  ⟨harrisSplitCartanLie_injective, harrisSplitCartanLie_commute, harrisSplitCartan_add⟩

end Langlands.Shimura
