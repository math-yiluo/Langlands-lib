import Langlands.Stabilization.Local.AdelicInduction
import Langlands.Stabilization.Local.Weighted.TwistedHeight
import Langlands.Stabilization.Conventions.ProjectedHeight
import Langlands.Stabilization.Spectral.AdelicDiscreteModel

/-! # Projecting the twisted height of one finite component -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.FinitePlaceHeight

open Langlands.Global Langlands.Global.AdelicGroupPoints GroupScheme Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open Spectral AdelicInduction Weighted Conventions

attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {p : FinitePlace F}

/-- The restrictions of the global invariant characters span the local invariant
characters over the rationals, expressed after clearing denominators. -/
def Spans (C : Component D p) : Prop :=
  ∀ ψ : FixedCharacter C.X.α, ∃ (n : ℕ) (_ : 0 < n) (χ : invariantCharacter D.theta.asIso),
    characterRestrict C.iso.hom
      (rationalCharacters.baseChange (Spec.algebraMap F (FiniteCompletion F p)) χ.val) = n • ψ.val

/-- Single-place heights always descend to the local twisted height image.
At places satisfying the spanning condition the map is injective and proper. -/
def Statement : Prop :=
  ProjectedHeightStatement.{0} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} (P : AdelicDiscreteModel D) (p : FinitePlace F) (C : Component D p),
    ∃ (e : rationalPoints C.X.G ≃ₜ* PlaceGroupPoints F G (.inr p))
      (σ : HeightImage C.X.α →+ P.A),
      (∀ z, ofPlace F G (.inr p) (e z) = C.single z) ∧
      (∀ z, P.B.height (ofPlace F G (.inr p) (e z)) = σ ((twistedHeight C.X.α).height z)) ∧
      (Spans C → Function.Injective σ ∧ (∀ T : Set P.A, IsCompact T → (σ ⁻¹' T).Finite) ∧
        Countable (HeightImage C.X.α))

end Langlands.Stabilization.Local.FinitePlaceHeight
