import Langlands.Endoscopy.Weighted.DiagramCartan

/-! # The ambient regularity test for the Lie parameter -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard
open scoped TensorProduct

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T}

/-- The character on the quotient torus whose pullback is the sum over
one orbit of the original root. -/
def IsDiagramNorm (T : DiagramTorusMaps D D' E A B) (α : D.I) (χ : D'.X) : Prop :=
  ∀ x, D'.datum.toLinearMap χ (T.π x) =
    diagramRootSum (D := D) T.θ (Function.minimalPeriod T.θ.indexEquiv α) α x

/-- Type three is detected by the half-root in the restricted system. -/
def DiagramHasHalfRoot (C : DiagramAmbient P H G) (α : D.I) : Prop :=
  ∃ β : D.I, ∀ y, D.datum.root' α (C.g y) = 2 * D.datum.root' β (C.g y)

/-- The value of the norm at which the restricted root occurs. -/
def diagramRootSign (C : DiagramAmbient P H G) (K : Type) [Field K] (α : D.I) : K := by
  classical
  exact if DiagramHasHalfRoot C α then -1 else 1

variable {K : Type} [Field K]

/-- The roots of the connected centralizer, in the quotient torus coordinates of `ε`. -/
def HasDiagramCentralizerRoots (C : DiagramAmbient P H G) (ε : D'.X →+ Additive Kˣ) : Prop :=
  Set.range G.datum.root' =
    (fun α => (D.datum.root' α).comp C.g) ''
      {α | ∃ χ, IsDiagramNorm T α χ ∧ ((ε χ).toMul : K) = diagramRootSign C K α}

/-- Avoid every twisted root hyperplane on the group side. -/
def DiagramGroupRegular (C : DiagramAmbient P H G) (γ : D'.X →+ Additive Kˣ) : Prop :=
  ∀ α χ, IsDiagramNorm T α χ → ((γ χ).toMul : K) ≠ diagramRootSign C K α

/-- Regularity against all ambient roots follows by testing the
exponential identity on their norm characters. -/
def DiagramAmbientRegularStatement : Prop :=
  ∀ {D D' E A B H G : BasedDatum.{0,0,0}} (T : DiagramTorusMaps D D' E A B)
    (P : DiagramRootTable T) (C : DiagramAmbient P H G),
    (∀ α, ∃! χ, IsDiagramNorm T α χ) ∧
    ∀ {K : Type} [Field K] [CharZero K] (ε γ : D'.X →+ Additive Kˣ),
    HasDiagramCentralizerRoots C ε → DiagramGroupRegular C γ →
    ∀ (exp : K → K), exp 0 = 1 →
    ∀ s z, IsDiagramSplitting K C s z → ∀ x y,
      let X := diagramToralPoint D' K (diagramFirstCoordinates K T (x, y))
      (∀ χ, ((γ χ).toMul : K) = ((ε χ).toMul : K) * exp (X χ)) →
      ToralRegular X ∧
      ToralRegular (diagramToralPoint H K (diagramBarredCoordinates K C (s x, (z y).1))) ∧
      ∀ w, ToralRegular (diagramToralPoint G K
        (diagramSecondCoordinates K C (s x, (z y).1, w)))


end Langlands.Endoscopy.Weighted
