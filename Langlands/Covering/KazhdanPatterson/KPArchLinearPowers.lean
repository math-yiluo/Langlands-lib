import Langlands.Covering.KazhdanPatterson.KPArchScaledTensor
import Langlands.Covering.KazhdanPatterson.KPArchCoverAssembly
import Langlands.Covering.KazhdanPatterson.KPArchComplexPositivity
import Langlands.Covering.KazhdanPatterson.KPArchimedeanPlaceSmooth

/-! # Normalized powers on the infinite adelic linear group -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open scoped Classical Matrix.Norms.Operator
namespace Langlands.KazhdanPatterson.KPArchRadial
open KTheory NumberField Global RealReductive ComplexPlace
open _root_.MeasureTheory _root_.MeasureTheory.Measure
variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "I" => NumberField.InfinitePlace K
local notation "L" => fun v : I => GeneralLinear r (placeCompletion K (.inr v))
local notation "G" => InfiniteAdelicGL K r

section Evaluation
variable (K r)

private def joinMatrix (x : ∀ v : I, Matrix (Fin r) (Fin r) (placeCompletion K (.inr v))) :
    Matrix (Fin r) (Fin r) (InfiniteAdeleRing K) := fun i j v => x v i j

private theorem joinMatrix_mul (x y : ∀ v : I, Matrix (Fin r) (Fin r) (placeCompletion K (.inr v))) :
    joinMatrix K r x * joinMatrix K r y = joinMatrix K r (fun v => x v * y v) := by
  apply Matrix.ext
  intro i j
  funext v
  change (kpInfiniteAdeleEval v).mapMatrix (joinMatrix K r x * joinMatrix K r y) i j = _
  rw [map_mul]
  rfl

private theorem joinMatrix_one : joinMatrix K r (fun _ => 1) = 1 := by
  apply Matrix.ext
  intro i j
  funext v
  change _ = (kpInfiniteAdeleEval v).mapMatrix (1 : Matrix (Fin r) (Fin r) (InfiniteAdeleRing K)) i j
  rw [map_one]
  rfl

private def joinGL (x : ∀ v : I, (L) v) : G where
  val := joinMatrix K r (fun v => (x v).val)
  inv := joinMatrix K r (fun v => (x v).inv)
  val_inv := by simp only [joinMatrix_mul, Units.val_inv, joinMatrix_one]
  inv_val := by simp only [joinMatrix_mul, Units.inv_val, joinMatrix_one]

/-- Simultaneous evaluation at all infinite places, with the product topology. -/
def infiniteCoordinates : G ≃ₜ* (∀ v : I, (L) v) where
  toFun x v := Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v) x
  invFun := joinGL K r
  left_inv x := Units.ext (Matrix.ext fun _ _ => rfl)
  right_inv x := funext fun v => Units.ext (Matrix.ext fun _ _ => rfl)
  map_mul' x y := funext fun v => map_mul (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v)) x y
  continuous_toFun := continuous_pi fun v =>
    Continuous.generalLinearGroup_map (continuous_kpInfiniteAdeleEval v)
  continuous_invFun := by
    rw [Units.continuous_iff]
    constructor
    · refine continuous_matrix fun i j => continuous_pi fun v => ?_
      have h : Continuous (fun x : ∀ w : I, (L) w => (x v).val) :=
        Units.continuous_val.comp (continuous_apply v)
      exact (continuous_apply j).comp ((continuous_apply i).comp h)
    · refine continuous_matrix fun i j => continuous_pi fun v => ?_
      have h : Continuous (fun x : ∀ w : I, (L) w => (x v).inv) :=
        Units.continuous_coe_inv.comp (continuous_apply v)
      exact (continuous_apply j).comp ((continuous_apply i).comp h)
end Evaluation

variable [IsTotallyComplex K] [MeasurableSpace (GeneralLinear r ℂ)] [BorelSpace (GeneralLinear r ℂ)]
  (μ : Measure (GeneralLinear r ℂ)) [IsHaarMeasure μ] (n : ℕ) [NeZero n]

/-- The tensor of the linear matching powers at all infinite places. -/
def archLinearPower (R : I → ℝ) (j : ℕ) (x : G) : ℂ :=
  ∏ v, linearPower (IsTotallyComplex.isComplex v) μ n (R v) j
    (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v) x)

theorem archLinearPower_scaled [MeasurableSpace G] [BorelSpace G] (m : Measure G) [IsHaarMeasure m] :
    ∃ a : ℝ, ∀ R, IsScaledPowerFamily m (archLinearPower μ n R) a := by
  have hl (v : I) := kpTrace_place_topology K r (.inr v)
  have : ∀ v : I, T2Space ((L) v) := fun v => (hl v).1
  have : ∀ v : I, LocallyCompactSpace ((L) v) := fun v => (hl v).2.1
  have : ∀ v : I, SecondCountableTopology ((L) v) := fun v => (hl v).2.2
  let e := (infiniteCoordinates K r).symm
  have : LocallyCompactSpace G := e.toHomeomorph.locallyCompactSpace_iff.mp inferInstance
  have : SecondCountableTopology G := e.symm.toHomeomorph.secondCountableTopology
  let : ∀ v : I, MeasurableSpace ((L) v) := fun _ => borel _
  have : ∀ v : I, BorelSpace ((L) v) := fun _ => ⟨rfl⟩
  let η : ∀ v : I, Measure ((L) v) := fun _ => haar
  have : ∀ v : I, IsHaarMeasure (η v) := fun _ => by unfold η; infer_instance
  obtain ⟨d, _, hd⟩ := exists_scaled_tensor e.toMonoidHom η m e.toHomeomorph.isProperMap e.surjective
  choose a ha using fun v : I => linearPower_scaled (IsTotallyComplex.isComplex v) μ (η v) n
  refine ⟨d * ∏ v, a v, fun R => hd _ _ a (fun v => ha v (R v)) ?_⟩
  intro j x
  apply Finset.prod_congr rfl
  intro v _
  exact congrArg (linearPower (IsTotallyComplex.isComplex v) μ n (R v) j)
    (congrFun (e.symm_apply_apply x) v)

private theorem archLinearPower_real (R : I → ℝ) (j : ℕ) (x : G) :
    archLinearPower μ n R j x = ((∏ v, (linearPower (IsTotallyComplex.isComplex v) μ n (R v) j
      (infiniteCoordinates K r x v)).re : ℝ) : ℂ) := by
  rw [Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro v _
  refine Complex.ext rfl ?_
  exact (linearPower_nonneg (IsTotallyComplex.isComplex v) n μ (R v) j _).2

theorem archLinearPower_nonneg (R : I → ℝ) (j : ℕ) (x : G) :
    0 ≤ (archLinearPower μ n R j x).re ∧ (archLinearPower μ n R j x).im = 0 := by
  rw [archLinearPower_real]
  exact ⟨Finset.prod_nonneg fun v _ =>
    (linearPower_nonneg (IsTotallyComplex.isComplex v) n μ (R v) j _).1, rfl⟩

/-- A single choice of radii detects the whole compact set, for all powers. -/
theorem exists_archLinearPower_pos {D : Set G} (hD : IsCompact D) :
    ∃ R : I → ℝ, ∀ j, ∀ x ∈ D, 0 < (archLinearPower μ n R j x).re := by
  choose R hR using fun v : I => exists_detection_radius (IsTotallyComplex.isComplex v) n
    (hD.image ((continuous_apply v).comp (infiniteCoordinates K r).continuous))
  refine ⟨R, fun j x hx => ?_⟩
  rw [archLinearPower_real]
  exact Finset.prod_pos fun v _ => linearPower_pos (IsTotallyComplex.isComplex v) n μ
    (hR v _ ⟨x,hx,rfl⟩) j

end Langlands.KazhdanPatterson.KPArchRadial
