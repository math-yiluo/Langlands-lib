import Langlands.Stabilization.Singular.PlaceOrbitalStage
import Langlands.Stabilization.Singular.FactoredTransfer
import Langlands.Stabilization.Singular.JointLevel

/-! # Joint orbital distributions at a finite adelic level -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Function
open Langlands.Global Langlands.TraceFormula Langlands.BaseChange
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Singular
open Elliptic

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrbitMeasureSystem

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {r : SemisimpleDatum F G}
    (A : OrbitMeasureSystem r) (Δ : ∀ v : Place F, ConjClasses (PlaceGroupPoints F G v) → ℂ)

/-- The local signed distribution, with argument at a single place. -/
def signedLocal (v : Place F) (f : PlaceGroupPoints F G v → ℂ) : ℂ :=
  ∑ᶠ c, Δ v c * ((placeClassSign r.hG v c : ℤ) : ℂ) * placeOrbitalValue r v (A.L v) f c

/-- The contribution from unit tests outside the chosen level. -/
def awayFactor (S : Finset (Place F)) (v : Place F) : ℂ :=
  if v ∈ S then 1 else A.signedLocal Δ v
    ((A.U v : Set (PlaceGroupPoints F G v)).indicator (fun _ => 1))

end OrbitMeasureSystem

/-- A joint test at the level of a normalized system has orbital sum given
by a finite product functional times the product of the away factors. -/
def JointOrbitalProductStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [(haar : Measure (AdelicGroupPoints F G)).IsMulRightInvariant]
    (r : SemisimpleDatum F G) (A : OrbitMeasureSystem r) (S : Finset (Place F)), S = A.S →
    ∀ (Δ : ∀ v : Place F, ConjClasses (PlaceGroupPoints F G v) → ℂ)
      (ω : AdelicClasses F G r.geometricClass → r.parameters →* ℂˣ) (κ : r.parameters),
      (∀ b, (mulSupport fun v => Δ v (classAt b v)).Finite ∧
          (∏ᶠ v, Δ v (classAt b v)) = (ω b κ : ℂ)) →
      let d := fun i : S => A.signedLocal Δ i
      (∀ v, IsStageFunctional (A.signedLocal Δ v)) ∧
      (mulSupport (A.awayFactor Δ S)).Finite ∧ (∃ W, IsProductFunctional d W) ∧
      ∀ W, IsProductFunctional d W → ∀ (t : AdelicRepresentatives F G r.geometricClass)
        (g : (∀ i : S, PlaceGroupPoints F G i) → ℂ), Continuous g → HasCompactSupport g →
        r.kappaOrbitalSum ω (orbitalValue A.M (jointLevelTest A.U S g) ∘
          adelicPoint F G r.geometricClass t) κ = (∏ᶠ v, A.awayFactor Δ S v) * W g

end Langlands.Stabilization.Singular
