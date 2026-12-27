import Langlands.Endoscopy.EllipticSL2.RealConeOrbitalTransfer
import Langlands.Endoscopy.EllipticSL2.RealConeComparison

/-! # Comparison on the root cover and the auxiliary torus with measured Jordan orbits -/

noncomputable section
open scoped MatrixGroups QuadraticAlgebra Topology
open MeasureTheory Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.Cone
attribute [local instance high] torusTopology
set_option autoImplicit false

theorem interpolates_target_mul_unit_iff {X R : Type*} (E : X → R → ℂ) (v : X → ℂ)
    (u : ℂˣ) : Interpolates E (fun x => v x * (u : ℂ)) ↔ Interpolates E v := by
  rw [Interpolates.iff_relations, Interpolates.iff_relations]
  simp only [← mul_assoc, ← Finset.sum_mul, mul_eq_zero, Units.ne_zero, or_false]

variable {d : ℝ} {z₀ : Torus d} (hz : z₀.val.val.im = 0)
  (A : JordanMeasure (re_sq hz) (by norm_num : (1 : ℝ) ^ 2 = 1))
  (B : JordanMeasure (re_sq hz) (by norm_num : (-1 : ℝ) ^ 2 = 1))

namespace Presentation
variable {Y P : Type} (D : Presentation d Y P)

/-- The weighted Jordan orbital integrals paired with reading a lifted target test. -/
def measuredEndpoint (b : P) (p m c : ℂ) : groupTests ⊕ Y → ℂ :=
  Sum.elim (fun f => p * A.orbit f + m * B.orbit f) (fun g => c * D.read g b)

theorem measuredEndpoint_eq (b : P) (p m c : ℂ) :
    D.measuredEndpoint hz A B b p m c = D.liftedEndpoint hz b (p * A.scale) (m * B.scale) c := by
  funext u
  cases u with
  | inl f => exact congrFun (orbitalEndpoint_eq hz A B p m c) (.inl f)
  | inr g => rfl

end Presentation

variable [Fact (¬ IsSquare d)] {S : Set (Torus d)} (hS : ∀ z ∈ S, z.val.val.im ≠ 0)
  (a t : ℝˣ) {u : ℝˣ} (ν : RegularMeasures d u)
  {ρ : (Extension d)ˣ →* ℂˣ} (hρ : (fun y => (ρ y : ℂ)) ∈ smoothUnits d)
  (χ : (Extension d)ˣ →* ℂˣ) (θ : Torus d →* ℂˣ) (s : ℝˣ)
  (hχ : IsChi d χ) (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1)
  (p m c : ℂ)

include hχ hθ in
/-- Algebraic comparison on the fibre product, row by row, even before imposing
compatibility on the regular measures. -/
theorem orbital_comparison_iff (σ : S → auxiliaryPullback d) (b : auxiliaryPullback d) :
    let M := (auxiliaryMu ρ (localStatement.2.1 d).1 b : ℂ)
    Interpolates (rootRows a t ν hS fun z => (σ z).val.2)
      ((Presentation.genuine d).measuredEndpoint hz A B b.val.2 p m c) ↔
    Interpolates (auxiliaryRows a t ν hρ χ θ s hS fun z => (σ z).val.1)
      ((Presentation.auxiliary hρ).measuredEndpoint hz A B b.val.1 (p * M) (m * M) c) := by
  intro M
  let e := Equiv.sumCongr (Equiv.refl groupTests) (realTestComparison hρ).toEquiv
  let W := auxiliaryMu ρ (localStatement.2.1 d).1
  let E := rootRows a t ν hS fun z => (σ z).val.2
  let v := (Presentation.genuine d).measuredEndpoint hz A B b.val.2 p m c
  have hr : (auxiliaryRows a t ν hρ χ θ s hS fun z => (σ z).val.1) ∘ e =
      fun x z => E x z * (W (σ z) : ℂ) := by
    funext x z
    cases x with
    | inl f => exact auxiliaryOrbitSum_eq _ _ _ _ _ _ _ _ _ (localStatement.2.1 d).1 hχ hθ (σ z)
    | inr g => exact realTestComparison_apply hρ g (σ z)
  have hv : (Presentation.auxiliary hρ).measuredEndpoint hz A B b.val.1 (p * M) (m * M) c ∘ e =
      fun x => v x * (W b : ℂ) := by
    funext x
    cases x with
    | inl f =>
      change p * M * A.orbit f + m * M * B.orbit f = (p * A.orbit f + m * B.orbit f) * M
      ring
    | inr g =>
      change c * (realTestComparison hρ g).val.val b.val.1 = c * g.val.val b.val.2 * M
      rw [realTestComparison_apply hρ g b, mul_assoc]
  rw [← interpolates_equiv_iff e, hr, hv, interpolates_mul_units_iff E _ (fun z => W (σ z)),
    interpolates_target_mul_unit_iff E v (W b)]

include hχ hθ in
/-- Allow the two presentations to use different quotient measures on each Jordan orbit. -/
theorem orbital_comparison_change_iff
    (A' : JordanMeasure (re_sq hz) (by norm_num : (1 : ℝ) ^ 2 = 1))
    (B' : JordanMeasure (re_sq hz) (by norm_num : (-1 : ℝ) ^ 2 = 1))
    (σ : S → auxiliaryPullback d) (b : auxiliaryPullback d) :
    let M := (auxiliaryMu ρ (localStatement.2.1 d).1 b : ℂ)
    Interpolates (rootRows a t ν hS fun z => (σ z).val.2)
      ((Presentation.genuine d).measuredEndpoint hz A B b.val.2 p m c) ↔
    Interpolates (auxiliaryRows a t ν hρ χ θ s hS fun z => (σ z).val.1)
      ((Presentation.auxiliary hρ).measuredEndpoint hz A' B' b.val.1
        (p * M * A.scale / A'.scale) (m * M * B.scale / B'.scale) c) := by
  intro M
  refine (orbital_comparison_iff hz A B hS a t ν hρ χ θ s hχ hθ p m c σ b).trans ?_
  rw [Presentation.measuredEndpoint_eq, Presentation.measuredEndpoint_eq,
    div_mul_cancel₀ _ A'.scale_ne_zero, div_mul_cancel₀ _ B'.scale_ne_zero]

variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [MeasurableSpace (Torus d)] (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]
  (dt : Measure (Torus d)) (hu : u ∉ normSubgroup d)
  (hν : ∀ z h, CompatibleOrbits μ dt (ν z h))

include hu hν in
theorem root_orbital_iff (σ : S → rootCover d) (b : rootCover d)
    (hσ : ∀ z, rootProjection d (σ z) = z.val) (hb : rootProjection d b = z₀) :
    let K := c * (liftSign (localStatement.2.1 d).1 b : ℂ) * factor μ dt (realLambda a) t
    Interpolates (rootRows a t ν hS σ) ((Presentation.genuine d).measuredEndpoint hz A B b p m c) ↔
      p = K / A.scale ∧ m = -K / B.scale ∧ (c = 0 ∨ z₀ ∈ closure S) := by
  intro K
  rw [Presentation.measuredEndpoint_eq, rootRows_iff hS hz a t ν μ dt hu hν _ _ c σ b hσ hb,
    eq_div_iff A.scale_ne_zero, eq_div_iff B.scale_ne_zero]

include hu hν hχ hθ in
theorem auxiliary_orbital_iff (τ : S → (Extension d)ˣ) (y : (Extension d)ˣ)
    (hτ : ∀ z, hilbertMap d (τ z) = z.val) (hy : hilbertMap d y = z₀) :
    let K := c * (ρ y : ℂ) * factor μ dt (realLambda a) t
    Interpolates (auxiliaryRows a t ν hρ χ θ s hS τ)
      ((Presentation.auxiliary hρ).measuredEndpoint hz A B y p m c) ↔
      p = K / A.scale ∧ m = -K / B.scale ∧ (c = 0 ∨ z₀ ∈ closure S) := by
  intro K
  rw [Presentation.measuredEndpoint_eq,
    auxiliaryRows_iff hS hz a t ν hρ χ θ s μ dt hu hν _ _ c hχ hθ τ y hτ hy,
    eq_div_iff A.scale_ne_zero, eq_div_iff B.scale_ne_zero]

end Langlands.Endoscopy.EllipticSL2.RealSheets.Cone
