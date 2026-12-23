import Langlands.Ngo.Hitchin.ComponentCurve
import Langlands.Ngo.Hitchin.InducedAction
import Langlands.Ngo.Hitchin.NeutralNorm
import Langlands.Ngo.Hitchin.ReductionAtlas

/-! # Lifted charts for the norm and differences on an induced torus -/

universe u v w e
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option maxHeartbeats 900000

/-- For a tame cover of smooth curves with a simply transitive action over
a nonempty étale locus, both neutral norm presentations for the induced
action on a power of the restriction of units admit lifted Picard charts. -/
def InducedReductionAtlasStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    {Z : Scheme.{u}} {p : Z ⟶ X.left}, ComponentDeck.CurveProperties p X.hom →
    ∀ {J K W : CommGroupScheme X.left}
      [IsAffineHom J.X.hom] [Smooth J.X.hom] [GeometricallyConnected J.X.hom]
      {G : Type v} [Group G] [Fintype G] {I : Type w} [Fintype I]
      {N : Type e} [AddCommGroup N] (E : UnitRestriction p J) (σ : G →* Aut (Over.mk p))
      (D : PowerCoordinates J K I) (b : Module.Basis I ℤ N) (ρ : Representation ℤ G N)
      (Q : PowerCoordinates K W G) (O : X.left.Opens) [Etale (p ∣_ O)],
      (O : Set X.left).Nonempty → IsUnit (Fintype.card G : k) →
      (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x y : Spec (.of Ω) ⟶ Z),
        x ≫ p = y ≫ p → Set.range (x ≫ p) ⊆ (O : Set X.left) →
        ∃! g : G, y = x ≫ (σ g).asIso.hom.left) →
      ∀ A : Q.NeutralNorm (E.inducedAction σ D b ρ),
        Nonempty (ReductionAtlas X A.norm) ∧ Nonempty (ReductionAtlas X A.diff)

end Langlands.Ngo.Hitchin
