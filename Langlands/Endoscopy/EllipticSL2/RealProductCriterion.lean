import Langlands.Endoscopy.EllipticSL2.RealProductComparison

/-! # Detecting the comparison character from measured singular transfer -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups Topology
open MeasureTheory Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows
open Cone
attribute [local instance high] torusTopology
set_option autoImplicit false

variable {I J : Type*} [Fintype I] {d : I → ℝ} [∀ i, Fact (¬ IsSquare (d i))]
  {S : Set (Points d)} (hS : ∀ y ∈ S, ∀ i, (y i).val.val.im ≠ 0)
  (a t : I → ℝˣ) {u : I → ℝˣ} (ν : ∀ i, RegularMeasures (d i) (u i))
  [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))] [∀ i, MeasurableSpace (Torus (d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (d i)))
  (hu : ∀ i, u i ∉ normSubgroup (d i)) (hν : ∀ i z h, CompatibleOrbits (μ i) (dt i) (ν i z h))

include hu hν in
theorem root_eq (σ : S → ∀ i, rootCover (d i)) (hσ : ∀ r, project (genuine d) (σ r) = r.val)
    (f : I → groupTests) (r : S) :
    root a t ν hS σ f r = regular μ dt (realLambda ∘ a) t S f r * (weight (genuine d) (σ r) : ℂ) := by
  rw [regular, weight, Units.coe_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hp : rootProjection (d i) (σ r i) = r.val i := congrFun (hσ r) i
  have he := (transfersRoot_iff_eq_realGenuineTransfer (a i) (μ i) (dt i) (t i) (f i)
    (hu i) (hν i) _).mpr rfl
  rw [← he (r.val i) (hS r.val r.property i) (σ r i) hp]
  change (realGenuineTestsEquiv _ (realTransfer (a i) (μ i) (dt i) (t i) (f i))).val.val (σ r i) = _
  rw [realGenuineTestsEquiv_apply, hp, realTransfer,
    testTransfer_regular (μ i) (dt i) _ _ _ (hS r.val r.property i)]
  rfl

variable {z : J → Points d} (hz : ∀ j i, (z j i).val.val.im = 0) (A : Measures hz)

/-- Coefficients on the Jordan products associated to a distribution of root-cover evaluations. -/
def rootCoefficients (b : J → ∀ i, rootCover (d i)) (c : J → ℂ) : J → (I → Bool) → ℂ :=
  weights hz A (factors μ dt (realLambda ∘ a) t) (fun j => c j * (weight (genuine d) (b j) : ℂ))

variable [Fintype J] [DecidableEq I] (hinj : Function.Injective z)
  (p : J → (I → Bool) → ℂ) (c : J → ℂ)

include hu hν hinj in
theorem genuine_iff (σ : S → ∀ i, rootCover (d i)) (b : J → ∀ i, rootCover (d i))
    (hσ : ∀ r, project (genuine d) (σ r) = r.val) (hb : ∀ j, project (genuine d) (b j) = z j) :
    Interpolates (liftedRows (genuine d) (root a t ν hS σ) σ)
      (liftedValues (genuine d) (orbitalSum hz A p) b c) ↔
      p = rootCoefficients a t μ dt hz A b c ∧ ∀ j, c j ≠ 0 → z j ∈ closure S :=
  lifted_orbital_iff (genuine d) b c hz A μ dt (realLambda ∘ a) t hinj hS p _ σ hσ hb
    (root_eq hS a t ν μ dt hu hν σ hσ)

variable {ρ : ∀ i, (Extension (d i))ˣ →* ℂˣ}
  (hρ : ∀ i, (fun y => (ρ i y : ℂ)) ∈ smoothUnits (d i))
  (χ : ∀ i, (Extension (d i))ˣ →* ℂˣ) (θ : ∀ i, Torus (d i) →* ℂˣ) (s : I → ℝˣ)
  (hχ : ∀ i, IsChi (d i) (χ i)) (hθ : ∀ i x, rootParameter (χ i) x * θ i (hilbertMap (d i) x) = 1)
  (σ : S → Pairs d) (b : J → Pairs d)
  (hσ : ∀ r, project (genuine d) (roots (σ r)) = r.val)
  (hb : ∀ j, project (genuine d) (roots (b j)) = z j)

include hu hν hinj hχ hθ hσ hb in
theorem auxiliary_iff :
    Interpolates (liftedRows (classicalTests hρ) (auxiliary a t ν ρ χ θ s hS (units ∘ σ)) (units ∘ σ))
      (liftedValues (classicalTests hρ) (orbitalSum hz A p) (units ∘ b) c) ↔
      p = rootCoefficients a t μ dt hz A (roots ∘ b) (fun j => c j * (character ρ (b j) : ℂ)) ∧
        ∀ j, c j ≠ 0 → z j ∈ closure S := by
  rw [comparison_iff hS a t ν hρ χ θ s hχ hθ,
    genuine_iff hS a t ν μ dt hu hν hz A hinj p _ (roots ∘ σ) (roots ∘ b) hσ hb]
  simp only [ne_eq, mul_eq_zero, Units.ne_zero, or_false]

variable [∀ i, (dt i).IsHaarMeasure]

omit [Fintype J] [DecidableEq I] in
theorem rootCoefficients_injective (y : J → ∀ i, rootCover (d i)) :
    Function.Injective (rootCoefficients a t μ dt hz A y) := by
  intro v w h
  funext j
  have he := congrFun (congrFun h j) (fun _ => true)
  unfold rootCoefficients weights at he
  refine mul_right_cancel₀ (Units.ne_zero (weight (genuine d) (y j))) (mul_right_cancel₀ ?_ he)
  refine Finset.prod_ne_zero_iff.mpr fun i _ => div_ne_zero (mul_ne_zero ?_ ?_) (A j i true).scale_ne_zero
  · simp [sign]
  · exact real_factor_ne_zero (μ i) (dt i) (t i) (a i)

include hu hν hinj hχ hθ hσ hb in
/-- With the source and all target coefficients fixed, simultaneous validity in both
presentations detects the product formula on the support of the target distribution. -/
theorem same_coefficients_iff
    (h : Interpolates (liftedRows (genuine d) (root a t ν hS (roots ∘ σ)) (roots ∘ σ))
      (liftedValues (genuine d) (orbitalSum hz A p) (roots ∘ b) c)) :
    Interpolates (liftedRows (classicalTests hρ) (auxiliary a t ν ρ χ θ s hS (units ∘ σ)) (units ∘ σ))
      (liftedValues (classicalTests hρ) (orbitalSum hz A p) (units ∘ b) c) ↔
      ∀ j, c j ≠ 0 → character ρ (b j) = 1 := by
  obtain ⟨hp, hc⟩ :=
    (genuine_iff hS a t ν μ dt hu hν hz A hinj p c (roots ∘ σ) (roots ∘ b) hσ hb).mp h
  rw [auxiliary_iff hS a t ν μ dt hu hν hz A hinj p c hρ χ θ s hχ hθ σ b hσ hb, hp,
    and_iff_left hc, (rootCoefficients_injective a t μ dt hz A (roots ∘ b)).eq_iff]
  constructor
  · intro he j hj
    apply Units.ext
    exact mul_left_cancel₀ hj ((mul_one _).trans (congrFun he j)).symm
  · intro he
    funext j
    by_cases hj : c j = 0
    · simp [hj]
    rw [he j hj, Units.val_one, mul_one]

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows
