import Langlands.MeasureTheory.Function.LpIsometryFamily
import Langlands.Shimura.Unitary.HarrisBallMeasure

/-! # The induced isometric action on the negative ball

The reflection section converts the fractional linear action into a cocycle with values
in the stabilizer of the origin. A continuous isometric action of the stabilizer on the
fiber gives an isometric action on the space of square-integrable sections in this
trivialization.
-/

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ}

local notation "V" => (Fin r → ℂ)
local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "J" => signatureMatrix (r + 1) r

theorem ballReflection_preserves {z : V} (hz : z ∈ harrisNegativeBallSet r) :
    star (ballReflection z) * J * ballReflection z = J := by
  have h := harrisUnitaryMatrix_preserves_signature (harrisBallSection Unit () ⟨z, hz⟩)
  rwa [harrisUnitaryMatrix_harrisBallSection, harrisBallSectionMatrices_self] at h

private theorem preserves_mul {a b : A} (ha : star a * J * a = J)
    (hb : star b * J * b = J) : star (a * b) * J * (a * b) = J := by
  calc
    star (a * b) * J * (a * b) = star b * (star a * J * a) * b := by
      simp only [star_mul, Matrix.mul_assoc]
    _ = J := by rw [ha, hb]

theorem harrisBallCoordinates_mul_of_preserves {a b : A} (hb : star b * J * b = J)
    {z : V} (hz : z ∈ harrisNegativeBallSet r) :
    harrisBallCoordinates (a * b, z) = harrisBallCoordinates (a, harrisBallCoordinates (b, z)) :=
  harrisBallCoordinates_mul ((mem_harrisBallCoordinateDomain_iff b z).mpr
    (ballDenom_ne_zero hb ((mem_harrisNegativeBallSet_iff z).mp hz)))

theorem harrisBallCoordinates_mul_inv {a b : A} (ha : star a * J * a = J)
    {z : V} (hz : z ∈ harrisNegativeBallSet r) :
    harrisBallCoordinates ((a * b)⁻¹, z) =
      harrisBallCoordinates (b⁻¹, harrisBallCoordinates (a⁻¹, z)) := by
  rw [Matrix.mul_inv_rev, harrisBallCoordinates_mul_of_preserves (inv_preserves ha) hz]

/-- In the matrix model, the stabilizer of the origin consists of the matrices preserving
the signature form that fix the origin under the fractional linear action. -/
def ballStabilizerSet (r : ℕ) : Set (Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :=
  {k | star k * signatureMatrix (r + 1) r * k = signatureMatrix (r + 1) r ∧
    harrisBallCoordinates (k, 0) = 0}

/-- For a form-preserving matrix `a`, the element `s_z a s_(a⁻¹ · z)` obtained from the
reflection section `s`. -/
def ballCocycle (a : A) (z : V) : A :=
  ballReflection z * a * ballReflection (harrisBallCoordinates (a⁻¹, z))

theorem ballCocycle_mem {a : A} (ha : star a * J * a = J)
    {z : V} (hz : z ∈ harrisNegativeBallSet r) : ballCocycle a z ∈ ballStabilizerSet r := by
  let y := harrisBallCoordinates (a⁻¹, z)
  have hy : y ∈ harrisNegativeBallSet r := harrisBallCoordinates_mem (inv_preserves ha) hz
  have haz : harrisBallCoordinates (a, y) = z := by
    simpa only [Matrix.nonsing_inv_nonsing_inv a (det_ne_zero_of_preserves ha).isUnit] using
      harrisBallCoordinates_inv_harrisBallCoordinates (inv_preserves ha) hz
  have hzero : (0 : V) ∈ harrisNegativeBallSet r := (harrisBallOrigin r).2
  refine ⟨preserves_mul (preserves_mul (ballReflection_preserves hz) ha)
    (ballReflection_preserves hy), ?_⟩
  change harrisBallCoordinates ((ballReflection z * a) * ballReflection y, (0 : V)) = 0
  rw [harrisBallCoordinates_mul_of_preserves (ballReflection_preserves hy) hzero,
    harrisBallCoordinates_ballReflection_zero ((mem_harrisNegativeBallSet_iff y).mp hy),
    harrisBallCoordinates_mul_of_preserves ha hy, haz,
    harrisBallCoordinates_ballReflection_self ((mem_harrisNegativeBallSet_iff z).mp hz)]

theorem ballCocycle_mul {a b : A} (ha : star a * J * a = J)
    {z : V} (hz : z ∈ harrisNegativeBallSet r) :
    ballCocycle (a * b) z = ballCocycle a z * ballCocycle b (harrisBallCoordinates (a⁻¹, z)) := by
  have hy := harrisBallCoordinates_mem (inv_preserves ha) hz
  unfold ballCocycle
  rw [harrisBallCoordinates_mul_inv ha hz]
  let y := harrisBallCoordinates (a⁻¹, z)
  let w := harrisBallCoordinates (b⁻¹, y)
  change ballReflection z * (a * b) * ballReflection w =
    (ballReflection z * a * ballReflection y) * (ballReflection y * b * ballReflection w)
  symm
  calc
    _ = (ballReflection z * a) * (ballReflection y * ballReflection y) * b * ballReflection w := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [ballReflection_mul_self ((mem_harrisNegativeBallSet_iff y).mp hy), Matrix.mul_one]
      simp only [Matrix.mul_assoc]

theorem ballCocycle_one {z : V} (hz : z ∈ harrisNegativeBallSet r) :
    ballCocycle 1 z = 1 := by
  simp only [ballCocycle, inv_one, harrisBallCoordinates_one, Matrix.mul_one,
    ballReflection_mul_self ((mem_harrisNegativeBallSet_iff z).mp hz)]

theorem continuousOn_ballReflection :
    ContinuousOn (ballReflection : V → A) (harrisNegativeBallSet r) := by
  have h : ContinuousOn (fun z : V => harrisBallSectionMatrices Unit () z ())
      (harrisNegativeBallSet r) :=
    (continuous_apply ()).comp_continuousOn
      (contDiffOn_harrisBallSectionMatrices (r := r) (I := Unit) (d := ())).continuousOn
  exact h.congr (fun z _ => (harrisBallSectionMatrices_self () z).symm)

theorem continuousOn_harrisBallCoordinates :
    ContinuousOn (harrisBallCoordinates (r := r)) (harrisBallCoordinateDomain r) := by
  have hc : Continuous (ballColumn : V → Fin (r + 1) → ℂ) := by
    unfold ballColumn
    fun_prop
  have hmv : Continuous (fun p : A × V => p.1 *ᵥ ballColumn p.2) :=
    continuous_fst.matrix_mulVec (hc.comp continuous_snd)
  apply continuousOn_pi.mpr
  intro i
  change ContinuousOn (fun p : A × V => harrisBallCoordinates (p.1, p.2) i)
    (harrisBallCoordinateDomain r)
  simp only [harrisBallCoordinates_apply, ballDenom]
  exact ((continuous_apply i.castSucc).comp hmv).continuousOn.div
    ((continuous_apply (Fin.last r)).comp hmv).continuousOn
    (fun p hp => (mem_harrisBallCoordinateDomain_iff p.1 p.2).mp hp)

theorem continuousOn_ballCocycle {a : A} (ha : star a * J * a = J) :
    ContinuousOn (ballCocycle a) (harrisNegativeBallSet r) := by
  have hcoord : ContinuousOn (fun z : V => harrisBallCoordinates (a⁻¹, z))
      (harrisNegativeBallSet r) :=
    continuousOn_harrisBallCoordinates.comp
      ((continuous_const.prodMk continuous_id).continuousOn)
      (fun z hz => (mem_harrisBallCoordinateDomain_iff a⁻¹ z).mpr
        (ballDenom_ne_zero (inv_preserves ha) ((mem_harrisNegativeBallSet_iff z).mp hz)))
  exact (continuousOn_ballReflection.mul continuousOn_const).mul
    (continuousOn_ballReflection.comp hcoord (fun z hz =>
      harrisBallCoordinates_mem (inv_preserves ha) hz))

theorem ae_mem_harrisNegativeBallSet : ∀ᵐ z ∂ballMeasure r, z ∈ harrisNegativeBallSet r :=
  mem_ae_iff.mpr ballMeasure_compl

/-- A continuous action of the stabilizer of the origin by linear isometries of `F`,
expressed using functions of ambient matrices. -/
structure BallStabilizerAction (r : ℕ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] where
  toFun : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ → F →L[ℂ] F
  map_one : toFun 1 = 1
  map_mul : ∀ {a b}, a ∈ ballStabilizerSet r → b ∈ ballStabilizerSet r →
    toFun (a * b) = toFun a * toFun b
  norm_map : ∀ {a}, a ∈ ballStabilizerSet r → ∀ v, ‖toFun a v‖ = ‖v‖
  continuousOn : ContinuousOn toFun (ballStabilizerSet r)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

local notation "L²" => Lp F 2 (ballMeasure r)

private theorem aestronglyMeasurable_ballCocycle_apply (τ : BallStabilizerAction r F)
    {a : A} (ha : star a * J * a = J) :
    AEStronglyMeasurable (fun z => τ.toFun (ballCocycle a z)) (ballMeasure r) := by
  have hc : ContinuousOn (fun z => τ.toFun (ballCocycle a z)) (harrisNegativeBallSet r) :=
    τ.continuousOn.comp (continuousOn_ballCocycle ha) (fun _ hz => ballCocycle_mem ha hz)
  exact (hc.aestronglyMeasurable measurableSet_harrisNegativeBallSet).mono_ac
    (withDensity_absolutelyContinuous _ _)

/-- The operator of a form-preserving matrix on square-integrable sections in the
reflection trivialization. -/
def ballInducedOperator (τ : BallStabilizerAction r F) {a : A} (ha : star a * J * a = J) :
    L² →ₗᵢ[ℂ] L² :=
  (Langlands.isometryFamilyLp (fun z => τ.toFun (ballCocycle a z))
    (aestronglyMeasurable_ballCocycle_apply τ ha)
    (ae_mem_harrisNegativeBallSet.mono (fun _ hz => τ.norm_map (ballCocycle_mem ha hz)))).comp
      (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_harrisBallCoordinates (inv_preserves ha)))

theorem coeFn_ballInducedOperator (τ : BallStabilizerAction r F)
    {a : A} (ha : star a * J * a = J) (φ : L²) :
    ballInducedOperator τ ha φ =ᵐ[ballMeasure r]
      fun z => τ.toFun (ballCocycle a z) (φ (harrisBallCoordinates (a⁻¹, z))) := by
  let hf := measurePreserving_harrisBallCoordinates (inv_preserves ha)
  let ψ : L² := Lp.compMeasurePreserving _ hf φ
  filter_upwards [Langlands.coeFn_isometryFamilyLp _ (aestronglyMeasurable_ballCocycle_apply τ ha)
    (ae_mem_harrisNegativeBallSet.mono (fun _ hz => τ.norm_map (ballCocycle_mem ha hz)))
    ψ, Lp.coeFn_compMeasurePreserving φ hf] with z h hz
  change ψ z = φ (harrisBallCoordinates (a⁻¹, z)) at hz
  exact h.trans (congrArg (τ.toFun (ballCocycle a z)) hz)

theorem ballInducedOperator_one (τ : BallStabilizerAction r F)
    (ha : star (1 : A) * J * 1 = J) (φ : L²) :
    ballInducedOperator τ ha φ = φ := by
  apply Lp.ext
  filter_upwards [coeFn_ballInducedOperator τ ha φ, ae_mem_harrisNegativeBallSet] with z h hz
  simpa only [inv_one, harrisBallCoordinates_one, ballCocycle_one hz, τ.map_one,
    one_apply_eq_self] using h

theorem ballInducedOperator_mul (τ : BallStabilizerAction r F)
    {a b : A} (ha : star a * J * a = J) (hb : star b * J * b = J)
    (hab : star (a * b) * J * (a * b) = J) (φ : L²) :
    ballInducedOperator τ hab φ = ballInducedOperator τ ha (ballInducedOperator τ hb φ) := by
  let hf := measurePreserving_harrisBallCoordinates (inv_preserves ha)
  apply Lp.ext
  filter_upwards [coeFn_ballInducedOperator τ hab φ,
    coeFn_ballInducedOperator τ ha (ballInducedOperator τ hb φ),
    hf.quasiMeasurePreserving.ae_eq_comp (coeFn_ballInducedOperator τ hb φ),
    ae_mem_harrisNegativeBallSet] with z h1 h2 h3 hz
  simp only [Function.comp_apply] at h3
  simp only [h1, h2, h3, harrisBallCoordinates_mul_inv ha hz, ballCocycle_mul ha hz,
    τ.map_mul (ballCocycle_mem ha hz)
      (ballCocycle_mem hb (harrisBallCoordinates_mem (inv_preserves ha) hz)),
    mul_apply_eq_comp]

private theorem ballInducedOperator_congr (τ : BallStabilizerAction r F)
    {a b : A} (ha : star a * J * a = J) (hb : star b * J * b = J) (h : a = b) :
    ballInducedOperator τ ha = ballInducedOperator τ hb := by
  subst b
  rfl

/-- The square-integrable induced action for a group given by form-preserving matrices. -/
def ballInduced {H : Type*} [Group H] (m : H →* A) (hm : ∀ g, star (m g) * J * m g = J)
    (τ : BallStabilizerAction r F) : H →* (L² →L[ℂ] L²) where
  toFun g := (ballInducedOperator τ (hm g)).toContinuousLinearMap
  map_one' := by
    apply ContinuousLinearMap.ext
    intro φ
    change ballInducedOperator τ (hm 1) φ = φ
    have h1 : star (1 : A) * J * 1 = J := by simp
    rw [ballInducedOperator_congr τ (hm 1) h1 (map_one m), ballInducedOperator_one]
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro φ
    change ballInducedOperator τ (hm (g * h)) φ =
      ballInducedOperator τ (hm g) (ballInducedOperator τ (hm h) φ)
    have hgh := preserves_mul (hm g) (hm h)
    rw [ballInducedOperator_congr τ (hm (g * h)) hgh (map_mul m g h)]
    exact ballInducedOperator_mul τ (hm g) (hm h) hgh φ

theorem coeFn_ballInduced {H : Type*} [Group H] (m : H →* A)
    (hm : ∀ g, star (m g) * J * m g = J) (τ : BallStabilizerAction r F) (g : H) (φ : L²) :
    ballInduced m hm τ g φ =ᵐ[ballMeasure r]
      fun z => τ.toFun (ballCocycle (m g) z) (φ (harrisBallCoordinates ((m g)⁻¹, z))) :=
  coeFn_ballInducedOperator τ (hm g) φ

@[simp]
theorem norm_ballInduced_apply {H : Type*} [Group H] (m : H →* A)
    (hm : ∀ g, star (m g) * J * m g = J) (τ : BallStabilizerAction r F) (g : H) (φ : L²) :
    ‖ballInduced m hm τ g φ‖ = ‖φ‖ :=
  (ballInducedOperator τ (hm g)).norm_map φ

end Langlands.Shimura
