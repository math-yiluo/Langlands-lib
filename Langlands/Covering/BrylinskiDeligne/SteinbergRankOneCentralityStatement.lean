import Langlands.Covering.BrylinskiDeligne.SteinbergPresentation
import Mathlib.GroupTheory.Subgroup.Center

/-!
# Centrality of the rank-one Steinberg projection

The rank-one case of Steinberg, *Lectures on Chevalley Groups* (AMS, 2016), Chapter 7,
Example (a), stated for the torus-defect quotient of Chapter 6, Theorem 8(b).
-/

namespace Langlands.Covering.BrylinskiDeligne

universe u v

/-- For every field `F` and rank-one presentation data whose root indices are exactly a root
`α` and its distinct opposite, the kernel of the projection from the Steinberg group (relations
(A) and (B′)) to the torus-defect quotient (adding (C)) lies in the center of the Steinberg
group. -/
def SteinbergRankOneCentralityStatement : Prop :=
  ∀ (F : Type u) [Field F] {ι : Type v} (D : SteinbergPresentationData ι),
    D.rank = .one →
    (∃ α : ι, D.opposite α ≠ α ∧ ∀ β : ι, β = α ∨ β = D.opposite α) →
    (SteinbergGroup.toTorusDefectQuotient (F := F) D).ker ≤
      Subgroup.center (SteinbergGroup F D)

end Langlands.Covering.BrylinskiDeligne
