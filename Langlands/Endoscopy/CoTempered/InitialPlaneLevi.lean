import Langlands.Endoscopy.CoTempered.StarTableLift
import Langlands.Endoscopy.Classification.BinaryDouble

/-! # Normalized induction from the identity subgroup at the plane -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification GeneralLinear
universe t v k i g r o u

/-- Compare induction models using a single weight vector on the GL side.
The residual group and the radical are trivial at the split endpoint. -/
def InitialPlaneLeviStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {H R : B.C.G} {n : ℕ} (L : TableLevi B E H R n)
    (S : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E)) (a : B.S.Irr R),
    S.IsIrreducible → Subsingleton (B.Y.group R).X → Subsingleton L.U →
    ∀ (h : L.P = (B.Y.group H).identity.toSubgroup) (χ : (B.Y.group H).identity.toSubgroup →* ℂˣ),
      (∃ x : S, x ≠ 0 ∧ ∀ z : L.P,
        S.representation (L.equiv (L.decomp.projection z)).1 x =
          (χ (Subgroup.inclusion h.le z) : ℂ) • x) →
      Nonempty ((L.induced S a).representation.Equiv ((B.Y.group H).binaryInduced χ))

end Langlands.Endoscopy.CoTempered
