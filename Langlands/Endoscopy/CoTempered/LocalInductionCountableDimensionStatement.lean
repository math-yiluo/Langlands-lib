import Langlands.Endoscopy.Classification.LocalIntertwining
import Langlands.Representation.Smooth.AdmissibleCountableDimensionStatement

/-! # Countable dimension of the induced representations of a local packet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Packet

universe u v w i g r o a

/-- The carrier of the normalized parabolic induction `R.ind p c` of a local packet table
has at most countable dimension when the group `(B.group x).X` is first countable. -/
def LocalInductionCountableDimensionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (c : p.Class)
    [FirstCountableTopology (B.group x).X],
    Module.rank ℂ (Langlands.Induction.SmoothFunctions (R.model p).P
      (Langlands.twist (R.model p).half.toMonoidHom
        ((R.linear.inducing p c).comp (R.model p).project))) ≤ Cardinal.aleph0

end Langlands.Endoscopy.CoTempered
