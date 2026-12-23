import Langlands.Ngo.Hitchin.InducedAction
import Langlands.Ngo.Hitchin.NeutralNorm

/-! # Neutral norm presentations for an action with tame point stabilizers -/

universe u v w e
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false

/-- The induced action on powers of the restriction of units admits smooth
neutral norm and difference presentations if a common exponent of the
geometric point stabilizers is invertible in the ground field. -/
def TameInertiaNormStatement : Prop :=
  ∀ {k : Type u} [Field k] (X : Over (Spec (.of k))) {Z : Scheme.{u}} {p : Z ⟶ X.left}
    [IsFinite p] [Flat p] [LocallyOfFinitePresentation p]
    {J K W : CommGroupScheme X.left}
    [IsAffineHom J.X.hom] [Smooth J.X.hom] [GeometricallyConnected J.X.hom]
    {G : Type v} [Group G] [Fintype G] {I : Type w} [Fintype I]
    {N : Type e} [AddCommGroup N] (E : UnitRestriction p J) (σ : G →* Aut (Over.mk p))
    (D : PowerCoordinates J K I) (b : Module.Basis I ℤ N) (ρ : Representation ℤ G N)
    (Q : PowerCoordinates K W G) (n : ℕ), IsUnit (n : k) →
    (∀ (g : G) (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ Z),
      x ≫ (σ g).asIso.hom.left = x → g ^ n = 1) →
    Nonempty (Q.NeutralNorm (E.inducedAction σ D b ρ))

end Langlands.Ngo.Hitchin
