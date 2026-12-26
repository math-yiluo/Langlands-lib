import Langlands.Ngo.Hitchin.ComponentCurve
import Langlands.Ngo.Hitchin.InducedAction
import Langlands.Ngo.Hitchin.NeutralNorm
import Langlands.Ngo.Hitchin.Bun
import Langlands.GroupScheme.TorsorExtension

/-! # Geometric lifting of bundles along the two neutral norm presentations -/

universe u v w e
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option maxHeartbeats 900000

/-- For a cover of smooth curves with a simply transitive action over a nonempty étale
locus, and the induced action on a power of the restriction of units, every bundle under
the neutral fixed group on the base change of the curve to an algebraically closed field
lifts through the norm, and every bundle under the neutral kernel lifts through the sum of
the differences. -/
def InducedNeutralLiftsStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    {Z : Scheme.{u}} {p : Z ⟶ X.left}, ComponentDeck.CurveProperties p X.hom →
    ∀ {J K W : CommGroupScheme X.left}
      [IsAffineHom J.X.hom] [Smooth J.X.hom] [GeometricallyConnected J.X.hom]
      {G : Type v} [Group G] [Fintype G] {I : Type w} [Fintype I]
      {N : Type e} [AddCommGroup N] (E : UnitRestriction p J) (σ : G →* Aut (Over.mk p))
      (D : PowerCoordinates J K I) (b : Module.Basis I ℤ N) (ρ : Representation ℤ G N)
      (Q : PowerCoordinates K W G) (O : X.left.Opens) [Etale (p ∣_ O)],
      (O : Set X.left).Nonempty →
      (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x y : Spec (.of Ω) ⟶ Z),
        x ≫ p = y ≫ p → Set.range (x ≫ p) ⊆ (O : Set X.left) →
        ∃! g : G, y = x ≫ (σ g).asIso.hom.left) →
      ∀ (A : Q.NeutralNorm (E.inducedAction σ D b ρ))
        (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (c : Spec (.of Ω) ⟶ Spec (.of k)),
        (∀ R : Bun X A.fixed.group.toGrp (Over.mk c), ∃ P : Bun X K.toGrp (Over.mk c),
          Nonempty (FppfTorsor.Along ((GroupScheme.baseChange (family X (Over.mk c)).hom).map
            (CommGroupScheme.groupHom A.norm)) P R)) ∧
        (∀ R : Bun X A.kernel.group.toGrp (Over.mk c), ∃ P : Bun X W.toGrp (Over.mk c),
          Nonempty (FppfTorsor.Along ((GroupScheme.baseChange (family X (Over.mk c)).hom).map
            (CommGroupScheme.groupHom A.diff)) P R))

end Langlands.Ngo.Hitchin
