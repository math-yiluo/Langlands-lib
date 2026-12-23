import Langlands.Ngo.Hitchin.InducedAction
import Langlands.Ngo.Hitchin.SmoothNorm
import Langlands.GroupScheme.RelativeIdentityComponent

/-! # Connected fibres of the fixed group and the kernel of the norm -/

noncomputable section
universe u v w e
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.RelativeIdentityComponent

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option maxHeartbeats 900000

/-- For the induced action on a power of the restriction of units, the fixed
group and the kernel of the norm have connected residue fibres wherever the
cover is étale and the deck action is simply transitive on geometric fibres. -/
def RegularNormFibresStatement : Prop :=
  ∀ {Y Z : Scheme.{u}} {p : Z ⟶ Y} [IsProper p] [Surjective p]
    {J K W : CommGroupScheme Y} [Smooth J.X.hom]
    {G : Type v} [Group G] [Fintype G] {I : Type w} [Fintype I]
    {N : Type e} [AddCommGroup N] (E : UnitRestriction p J) (σ : G →* Aut (Over.mk p))
    (D : PowerCoordinates J K I) (b : Module.Basis I ℤ N) (ρ : Representation ℤ G N)
    (Q : PowerCoordinates K W G) (O : Y.Opens) [Etale (p ∣_ O)],
    (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x y : Spec (.of Ω) ⟶ Z),
      x ≫ p = y ≫ p → Set.range (x ≫ p) ⊆ (O : Set Y) → ∃! g : G, y = x ≫ (σ g).asIso.hom.left) →
    ∀ y ∈ O,
      ConnectedSpace (residueFiber (Q.fixedGroup (E.inducedAction σ D b ρ)).toGrp y).X.left ∧
      ConnectedSpace (residueFiber (Q.normKernel (E.inducedAction σ D b ρ)).toGrp y).X.left

end Langlands.Ngo.Hitchin
