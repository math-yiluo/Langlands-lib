import Langlands.Endoscopy.Classification.LocallyDiscrete

/-! # Discrete realization by locally finite families at positive degree -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Global GlobalPacket
open scoped Classical

universe u v w i g r o a e j z b n

/-- At a key of positive standard degree, a locally finite discrete realization
of a fibre satisfying the late identity `Extracted` is a finite one. -/
def PositiveLocallyDiscreteStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} (F : D.Fibre.{u,v,w,i,g,r,o,a,e,j,z} x),
    0 < x.G.degree →
    F.LocallyDiscrete.{u,v,w,i,g,r,o,a,e,j,z,b,n} → F.Extracted →
      F.Discrete.{u,v,w,i,g,r,o,a,e,j,z,b}

end Langlands.Endoscopy.Classification
