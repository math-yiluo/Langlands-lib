import Langlands.Representation.CuspidalInduction.GroupFlags
import Langlands.Representation.CuspidalInduction.WallDirection
/-! Build a direction from ambient tests before specializing any
of the subgroup carriers to a particular apartment. -/
noncomputable section
namespace CuspidalInduction
universe u v

section
variable {G : Type u} [Group G] [TopologicalSpace G]
    {T : Type v} {K : T → Subgroup G} {x y : T}

def assemble_direction (F : FlatModel K) (hx : x ∈ F.pts) (hy : y ∈ F.pts)
    (J U Q : Subgroup G) (compact : CompactSpace J)
    (B : AtPoint J F.L F.U F.Q) (P : AtPoint (K x) J U Q) (R : AtPoint (K y) J U Q)
    (left : CompatibleGroups (F.U ⊓ K x) (F.Q ⊓ K x) ((U ⊓ K x) ⊔ (F.U ⊓ J)) ((Q ⊓ K x) ⊔ (F.Q ⊓ J)))
    (right : CompatibleGroups (F.U ⊓ K y) (F.Q ⊓ K y) ((U ⊓ K y) ⊔ (F.U ⊓ J)) ((Q ⊓ K y) ⊔ (F.Q ⊓ J)))
    (grow : U ⊓ K x ≤ U ⊓ K y) (shrink : Q ⊓ K y ≤ Q ⊓ K x) :
    F.Direction hx hy U Q :=
  ⟨J,compact,B.sub,B.D,B.product,P,R,(F.atPt x hx).staged P B left,
    (F.atPt y hy).staged R B right,grow,shrink⟩

end
end CuspidalInduction
