import Langlands.Endoscopy.Classification.LocalPackets
import Langlands.Representation.Character.WeightedTest

noncomputable section
open scoped Classical

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification

universe u v w i g r o

/-- Full-group character independence, restriction of tests to components
and the determinant permutation on all admissible irreducible classes. -/
def ResidualSpectrumStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K),
    (B.group x).haar.Regular →
    B.Independent x ∧ B.S.ComponentTests (B.P x).group ∧
    ∀ χ : (B.group x).X →* ℂˣ,
      (∀ z, (χ z : ℂ) = if z ∈ (B.group x).identity then 1 else -1) →
      ∃ d : B.S.DetTwist (B.P x).group, ∀ a : LocalGroup.Irr.{g,r} (B.group x),
        Nonempty (((B.group x).model (d.twist a)).representation.Equiv
          (twist χ ((B.group x).model a).representation))

end Langlands.Endoscopy.Tempered
