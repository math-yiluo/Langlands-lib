import Langlands.Endoscopy.Classification.LateComparison

/-! # Discrete realization by locally finite families -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Global GlobalPacket
open scoped Classical

universe u v w i g r o a e j z b n

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K}

namespace PacketTable.Transfers.Fibre
variable {D : B.Transfers.{u,v,w,i,g,r,o,a}} {x : Key K}
    (F : D.Fibre.{u,v,w,i,g,r,o,a,e,j,z} x)

/-- For each selected auxiliary label, the main coefficient is a sum of
characters of discrete terms with nonnegative weights, with only finitely many
nonzero terms at each test. -/
def LocallyDiscrete : Prop :=
  ∀ ξ : F.dual, ∃ (ι : Type n) (π : ι → (B.group x).DiscreteTerm.{g,r,b}) (w : ι → ℝ)
      (_ : ∀ s, 0 ≤ w s)
      (hfin : ∀ f : (B.group x).IdentityTest,
        {s | (w s : ℂ) * (B.group x).theta (π s).label f.val ≠ 0}.Finite),
    ∀ f, F.R.main f (F.R.chosen ξ) =
      ∑ s ∈ (hfin f).toFinset, (w s : ℂ) * (B.group x).theta (π s).label f.val

end PacketTable.Transfers.Fibre

/-- When every point of the group at the key lies in its identity subgroup, a
locally finite discrete realization of a fibre satisfying the late identity
`Extracted` is a finite one. -/
def LocallyDiscreteStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} (F : D.Fibre.{u,v,w,i,g,r,o,a,e,j,z} x),
    (∀ y, y ∈ (B.group x).identity) →
    F.LocallyDiscrete.{u,v,w,i,g,r,o,a,e,j,z,b,n} → F.Extracted →
      F.Discrete.{u,v,w,i,g,r,o,a,e,j,z,b}

end Langlands.Endoscopy.Classification
