import Langlands.Shimura.Unitary.HarrisBallClosedAction

/-! # The Levi action and the reflection trivialization -/

noncomputable section

open Matrix MeasureTheory

open scoped NNReal

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ}

local notation "V" => (Fin r → ℂ)
local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "J" => signatureMatrix (r + 1) r
local notation "B" => harrisNegativeBallSet r
local notation "D" => HarrisClosedBall r
local notation "last" => Fin.last r

/-- Invertible block-diagonal matrices for the positive and negative coordinate blocks. -/
def ballComplexLeviSet (r : ℕ) : Set (Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :=
  {a | IsUnit a ∧ a * signatureMatrix (r + 1) r = signatureMatrix (r + 1) r * a}

private theorem commute_signatureMatrix_of_offDiag_eq_zero {a : A}
    (hcol : ∀ i : Fin r, a i.castSucc last = 0) (hrow : ∀ i : Fin r, a last i.castSucc = 0) :
    a * J = J * a := by
  ext i j
  rw [signatureMatrix, mul_diagonal, diagonal_mul]
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [hcol, hrow, Fin.is_lt]

theorem ballStabilizerSet_subset_complexLeviSet : ballStabilizerSet r ⊆ ballComplexLeviSet r := by
  intro a ha
  have hd : a last last ≠ 0 :=
    mem_harrisBallCoordinateDomain_zero.mp
      ((mem_harrisBallCoordinateDomain_iff _ _).mpr (ballDenom_ne_zero ha.1
        ((mem_harrisNegativeBallSet_iff _).mp (harrisBallOrigin r).2)))
  have hcol (i : Fin r) : a i.castSucc last = 0 := by
    have h := congrFun ha.2 i
    rw [harrisBallCoordinates_zero_apply] at h
    exact (div_eq_zero_iff.mp h).resolve_right hd
  have hrow (i : Fin r) : a last i.castSucc = 0 := by
    have he := congrFun₂ ha.1 i.castSucc last
    change (star a * J * a) i.castSucc last = J i.castSucc last at he
    have hJ : J i.castSucc last = 0 := Matrix.diagonal_apply_ne _ (Fin.castSucc_ne_last i)
    rw [hJ, Matrix.mul_apply, Fin.sum_univ_castSucc] at he
    simp only [hcol, mul_zero, Finset.sum_const_zero, zero_add] at he
    have h2 : (star a * J) i.castSucc last = -star (a last i.castSucc) := by
      simp [signatureMatrix, Matrix.mul_diagonal, Matrix.star_apply]
    rw [h2] at he
    simpa only [neg_eq_zero, star_eq_zero] using (mul_eq_zero.mp he).resolve_right hd
  exact ⟨(Matrix.isUnit_iff_isUnit_det a).mpr (det_ne_zero_of_preserves ha.1).isUnit,
    commute_signatureMatrix_of_offDiag_eq_zero hcol hrow⟩

theorem ballLeviFactor_mem_complexLeviSet {a : A} (ha : star a * J * a = J)
    {z : V} (hz : z ∈ harrisClosedBallSet r) : ballLeviFactor a z ∈ ballComplexLeviSet r := by
  refine ⟨IsUnit.of_mul_eq_one_right (ballLeviFactor a⁻¹ (harrisBallCoordinates (a, z))) ?_, ?_⟩
  · rw [← ballLeviFactor_mul (ballDenom_ne_zero_on_closedBall ha hz)
      (ballDenom_ne_zero_on_closedBall (inv_preserves ha)
        (harrisBallCoordinates_mem_closedBall ha hz)),
      Matrix.nonsing_inv_mul _ (det_ne_zero_of_preserves ha).isUnit, ballLeviFactor_one]
  · exact commute_signatureMatrix_of_offDiag_eq_zero
      (fun i => ballLevi_castSucc_last _ _ i) (fun i => ballLevi_last_castSucc _ _ i)

theorem continuousOn_ballLeviFactor :
    ContinuousOn (fun p : A × V => ballLeviFactor p.1 p.2) (harrisBallCoordinateDomain r) := by
  have hc : Continuous (ballColumn : V → Fin (r + 1) → ℂ) := by
    unfold ballColumn
    fun_prop
  have hd := ((continuous_apply last).comp (continuous_fst.matrix_mulVec (hc.comp continuous_snd)))
  change Continuous (fun p : A × V => ballDenom p.1 p.2) at hd
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simpa only [ballLeviFactor, ballLevi_last_last] using hd.continuousOn
  · simpa only [ballLeviFactor, ballLevi_last_castSucc] using continuousOn_const (c := (0 : ℂ))
  · simpa only [ballLeviFactor, ballLevi_castSucc_last] using continuousOn_const (c := (0 : ℂ))
  · rename_i i j
    simp only [ballLeviFactor, ballLevi_castSucc_castSucc, ballFactor, Matrix.of_apply]
    have hRow (i : Fin (r + 1)) : Continuous (fun p : A × V => p.1 i) :=
      (continuous_apply i).comp continuous_fst
    have hEntry (i j : Fin (r + 1)) : Continuous (fun p : A × V => p.1 i j) :=
      (continuous_apply j).comp (hRow i)
    have hcoord : ContinuousOn (fun p : A × V => harrisBallCoordinates p i)
        (harrisBallCoordinateDomain r) :=
      (continuous_apply i).comp_continuousOn (continuousOn_harrisBallCoordinates (r := r))
    exact (hEntry i.castSucc j.castSucc).continuousOn.sub
      (hcoord.mul (hEntry last j.castSucc).continuousOn)

/-- The Levi factor of the reflection sending `z` back to the origin. -/
def ballLeviTrivialization (z : V) : A := ballLeviFactor (ballReflection z) z

theorem ballLeviTrivialization_mem_complexLeviSet {z : V} (hz : z ∈ B) :
    ballLeviTrivialization z ∈ ballComplexLeviSet r :=
  ballLeviFactor_mem_complexLeviSet (ballReflection_preserves hz)
    (harrisNegativeBallSet_subset_closedBall hz)

theorem continuousOn_ballLeviTrivialization :
    ContinuousOn (ballLeviTrivialization (r := r)) B := by
  let f : V → A × V := fun z => (ballReflection (r := r) z, z)
  have hid : ContinuousOn (fun z : V => z) B := continuous_id.continuousOn
  have hc : ContinuousOn f B := (continuousOn_ballReflection (r := r)).prodMk hid
  have hm : Set.MapsTo f B (harrisBallCoordinateDomain r) := by
    intro z hz
    exact (mem_harrisBallCoordinateDomain_iff (ballReflection z) z).mpr
      (ballDenom_ne_zero (ballReflection_preserves hz) ((mem_harrisNegativeBallSet_iff z).mp hz))
  exact (continuousOn_ballLeviFactor (r := r)).comp' (f := f) hc hm

theorem ballCocycle_mul_ballLeviTrivialization {a : A} (ha : star a * J * a = J)
    {z : V} (hz : z ∈ B) :
    ballCocycle a z * ballLeviTrivialization (harrisBallCoordinates (a⁻¹, z)) =
      ballLeviTrivialization z * ballLeviFactor a (harrisBallCoordinates (a⁻¹, z)) := by
  let y := harrisBallCoordinates (a⁻¹, z)
  have hy : y ∈ B := harrisBallCoordinates_mem (inv_preserves ha) hz
  have hy0 := (mem_harrisNegativeBallSet_iff y).mp hy
  have hzero : (0 : V) ∈ B := (harrisBallOrigin r).2
  have hs := harrisBallCoordinates_ballReflection_zero hy0
  have haz : harrisBallCoordinates (a, y) = z := by
    simpa only [y, Matrix.nonsing_inv_nonsing_inv a (det_ne_zero_of_preserves ha).isUnit] using
      harrisBallCoordinates_inv_harrisBallCoordinates (inv_preserves ha) hz
  have hay := ballDenom_ne_zero ha hy0
  have hsz := ballDenom_ne_zero (ballReflection_preserves hz)
    ((mem_harrisNegativeBallSet_iff z).mp hz)
  have hprod : ballDenom (ballReflection z * a) y ≠ 0 := by
    rw [ballDenom_mul hay, haz]
    exact mul_ne_zero hsz hay
  have hsy0 := ballDenom_ne_zero (ballReflection_preserves hy)
    ((mem_harrisNegativeBallSet_iff _).mp hzero)
  have hprod' : ballDenom (ballReflection z * a)
      (harrisBallCoordinates (ballReflection y, 0)) ≠ 0 := by
    rw [hs]
    exact hprod
  have hsz' : ballDenom (ballReflection z) (harrisBallCoordinates (a, y)) ≠ 0 := by
    rw [haz]
    exact hsz
  have hk := ballLeviFactor_zero_of_commute (ballStabilizerSet_subset_complexLeviSet
    (ballCocycle_mem ha hz)).2
  change ballLeviFactor (ballReflection z * a * ballReflection y) 0 =
    ballReflection z * a * ballReflection y at hk
  rw [ballLeviFactor_mul hsy0 hprod', hs, ballLeviFactor_mul hay hsz', haz] at hk
  change (ballReflection z * a * ballReflection y) * ballLeviTrivialization y =
    ballLeviTrivialization z * ballLeviFactor a y
  rw [← hk, Matrix.mul_assoc, ballLeviTrivialization,
    ballLeviFactor_ballReflection_zero_mul_self hy0, Matrix.mul_one]
  rfl

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A continuous complex Levi representation whose restriction to the compact
stabilizer is isometric. -/
structure BallLeviAction (r : ℕ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] where
  toFun : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ → F →L[ℂ] F
  map_one : toFun 1 = 1
  map_mul : ∀ {a b}, a ∈ ballComplexLeviSet r → b ∈ ballComplexLeviSet r →
    toFun (a * b) = toFun a * toFun b
  norm_map : ∀ {a}, a ∈ ballStabilizerSet r → ∀ v, ‖toFun a v‖ = ‖v‖
  continuousOn : ContinuousOn toFun (ballComplexLeviSet r)

variable (τ : BallLeviAction r F)

/-- Restriction of the Levi representation to the real stabilizer of the origin. -/
def BallLeviAction.stabilizerAction : BallStabilizerAction r F where
  toFun := τ.toFun
  map_one := τ.map_one
  map_mul ha hb := τ.map_mul (ballStabilizerSet_subset_complexLeviSet ha)
    (ballStabilizerSet_subset_complexLeviSet hb)
  norm_map := τ.norm_map
  continuousOn := τ.continuousOn.mono ballStabilizerSet_subset_complexLeviSet

/-- The reflection trivialization as a weight in the invariant `L²` model. -/
def BallLeviAction.sectionWeight (C : ℝ≥0)
    (hC : ∀ z ∈ B, ballDensity z * ‖τ.toFun (ballLeviTrivialization z)‖ ^ 2 ≤ C) :
    BallSectionWeight r F where
  toFun z := τ.toFun (ballLeviTrivialization z)
  continuousOn := τ.continuousOn.comp continuousOn_ballLeviTrivialization
    (fun _ hz => ballLeviTrivialization_mem_complexLeviSet hz)
  bound := C
  norm_sq_mul_density_le := hC

/-- In the reflection trivialization the compact cocycle becomes the Levi
automorphy factor. -/
theorem BallLeviAction.trivialization_equivariance {a : A} (ha : star a * J * a = J)
    {z : V} (hz : z ∈ B) :
    τ.toFun (ballCocycle a z) * τ.toFun (ballLeviTrivialization (harrisBallCoordinates (a⁻¹, z))) =
      τ.toFun (ballLeviTrivialization z) *
        τ.toFun (ballLeviFactor a (harrisBallCoordinates (a⁻¹, z))) := by
  let y := harrisBallCoordinates (a⁻¹, z)
  have hy : y ∈ B := harrisBallCoordinates_mem (inv_preserves ha) hz
  rw [← τ.map_mul (ballStabilizerSet_subset_complexLeviSet (ballCocycle_mem ha hz))
      (ballLeviTrivialization_mem_complexLeviSet hy),
    ← τ.map_mul (ballLeviTrivialization_mem_complexLeviSet hz)
      (ballLeviFactor_mem_complexLeviSet ha (harrisNegativeBallSet_subset_closedBall hy)),
    ballCocycle_mul_ballLeviTrivialization ha hz]

end Langlands.Shimura
