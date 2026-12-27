import Langlands.Endoscopy.EllipticSL2.RealConeLift

/-! # Central comparison of genuine and auxiliary orbital interpolation -/

noncomputable section
open scoped MatrixGroups QuadraticAlgebra Topology
open MeasureTheory
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.Cone
attribute [local instance high] torusTopology
set_option autoImplicit false

variable {d : ℝ} [Fact (¬ IsSquare d)] {S : Set (Torus d)}
  (hS : ∀ z ∈ S, z.val.val.im ≠ 0) {z₀ : Torus d} (hz : z₀.val.val.im = 0)
  (a t : ℝˣ) {u : ℝˣ} (ν : RegularMeasures d u)

/-- Use the geometric orbital sum at a chosen root lift over each regular point. -/
def rootRows (hS : ∀ z ∈ S, z.val.val.im ≠ 0) (σ : S → rootCover d) :
    groupTests ⊕ realGenuineTests d → S → ℂ :=
  (Presentation.genuine d).liftedRows σ fun f z =>
    rootOrbitSum (ν z.val (hS z.val z.property)) f.val AbsoluteValue.abs (realLambda a) t (σ z)

variable {ρ : (Extension d)ˣ →* ℂˣ} (hρ : (fun y => (ρ y : ℂ)) ∈ smoothUnits d)
  (χ : (Extension d)ˣ →* ℂˣ) (θ : Torus d →* ℂˣ) (s : ℝˣ)

/-- Use the classical orbital sum at each chosen lift to the quadratic units. -/
def auxiliaryRows (hS : ∀ z ∈ S, z.val.val.im ≠ 0) (τ : S → (Extension d)ˣ) :
    groupTests ⊕ realAuxiliaryTests ρ → S → ℂ :=
  (Presentation.auxiliary hρ).liftedRows τ fun f z =>
    auxiliaryOrbitSum (ν z.val (hS z.val z.property)) f.val AbsoluteValue.abs
      (realLambda a) t ρ χ θ s (τ z)

variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [MeasurableSpace (Torus d)] (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]
  (dt : Measure (Torus d)) (hu : u ∉ normSubgroup d)
  (hν : ∀ z h, CompatibleOrbits μ dt (ν z h)) (p m c : ℂ)

include hu hν in
theorem rootRows_iff (σ : S → rootCover d) (b : rootCover d)
    (hσ : ∀ z, rootProjection d (σ z) = z.val) (hb : rootProjection d b = z₀) :
    Interpolates (rootRows a t ν hS σ) ((Presentation.genuine d).liftedEndpoint hz b p m c) ↔
      p = c * (liftSign (localStatement.2.1 d).1 b : ℂ) * factor μ dt (realLambda a) t ∧
      m = -(c * (liftSign (localStatement.2.1 d).1 b : ℂ) * factor μ dt (realLambda a) t) ∧
      (c = 0 ∨ z₀ ∈ closure S) := by
  unfold rootRows
  refine (Presentation.genuine d).lifted_iff σ _ hz b p m c μ dt (realLambda a) t
    hS hσ hb ?_
  intro f z
  have he := (transfersRoot_iff_eq_realGenuineTransfer a μ dt t f hu hν _).mpr rfl
  rw [← he z.val (hS z.val z.property) (σ z) (hσ z)]
  change (realGenuineTestsEquiv d (realTransfer a μ dt t f)).val.val (σ z) = _
  rw [realGenuineTestsEquiv_apply, hσ, realTransfer, testTransfer_regular μ dt _ _ f
    (hS z.val z.property)]
  rfl

variable (hχ : IsChi d χ) (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1)

include hu hν hχ hθ in
theorem auxiliaryRows_iff (τ : S → (Extension d)ˣ) (y : (Extension d)ˣ)
    (hτ : ∀ z, hilbertMap d (τ z) = z.val) (hy : hilbertMap d y = z₀) :
    Interpolates (auxiliaryRows a t ν hρ χ θ s hS τ)
      ((Presentation.auxiliary hρ).liftedEndpoint hz y p m c) ↔
      p = c * (ρ y : ℂ) * factor μ dt (realLambda a) t ∧
      m = -(c * (ρ y : ℂ) * factor μ dt (realLambda a) t) ∧ (c = 0 ∨ z₀ ∈ closure S) := by
  unfold auxiliaryRows
  refine (Presentation.auxiliary hρ).lifted_iff τ _ hz y p m c μ dt (realLambda a) t
    hS hτ hy ?_
  intro f z
  have he := (transfersAuxiliary_iff_eq_realAuxiliaryTransfer a μ dt t hρ f hu hν _ χ θ s
    hχ hθ).mpr rfl
  rw [← he z.val (hS z.val z.property) (τ z) (hτ z)]
  change (realAuxiliaryTestsEquiv hρ (realTransfer a μ dt t f)).val.val (τ z) = _
  rw [realAuxiliaryTestsEquiv_apply, hτ, realTransfer, testTransfer_regular μ dt _ _ f
    (hS z.val z.property)]
  rfl

include hu hν hχ hθ in
/-- On the fibre product the change of both cone coefficients is the
comparison character evaluated at the central lift. -/
theorem comparison_iff (σ : S → auxiliaryPullback d) (b : auxiliaryPullback d)
    (hσ : ∀ z, rootProjection d (σ z).val.2 = z.val) (hb : rootProjection d b.val.2 = z₀) :
    let M := (auxiliaryMu ρ (localStatement.2.1 d).1 b : ℂ)
    Interpolates (rootRows a t ν hS fun z => (σ z).val.2)
      ((Presentation.genuine d).liftedEndpoint hz b.val.2 p m c) ↔
    Interpolates (auxiliaryRows a t ν hρ χ θ s hS fun z => (σ z).val.1)
      ((Presentation.auxiliary hρ).liftedEndpoint hz b.val.1 (p * M) (m * M) c) := by
  intro M
  have hτ (z : S) : hilbertMap d (σ z).val.1 = z.val :=
    (show hilbertMap d (σ z).val.1 = rootProjection d (σ z).val.2 from (σ z).property).trans (hσ z)
  have hy : hilbertMap d b.val.1 = z₀ :=
    (show hilbertMap d b.val.1 = rootProjection d b.val.2 from b.property).trans hb
  rw [rootRows_iff hS hz a t ν μ dt hu hν p m c _ _ hσ hb,
    auxiliaryRows_iff hS hz a t ν hρ χ θ s μ dt hu hν _ _ c hχ hθ _ _ hτ hy]
  have hn : M ≠ 0 := Units.ne_zero _
  have hw : (liftSign (localStatement.2.1 d).1 b.val.2 : ℂ) * M = (ρ b.val.1 : ℂ) := by
    change _ * ((liftSign (localStatement.2.1 d).1 b.val.2 : ℂ) * (ρ b.val.1 : ℂ)) = _
    rw [← mul_assoc, ← sq, liftSign_sq, one_mul]
  have he : c * (ρ b.val.1 : ℂ) * factor μ dt (realLambda a) t =
      (c * (liftSign (localStatement.2.1 d).1 b.val.2 : ℂ) * factor μ dt (realLambda a) t) * M := by
    rw [← hw]
    ring
  rw [he, ← neg_mul _ M, mul_left_inj' hn, mul_left_inj' hn]

end Langlands.Endoscopy.EllipticSL2.RealSheets.Cone
