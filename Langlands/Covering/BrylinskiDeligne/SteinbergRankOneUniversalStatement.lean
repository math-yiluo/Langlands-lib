import Langlands.Covering.BrylinskiDeligne.SteinbergPresentation
import Langlands.GroupTheory.UniversalCentralExtension
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Universality of the rank-one Steinberg projection

The rank-one case of Steinberg, *Lectures on Chevalley Groups* (AMS, 2016), Chapter 7,
Theorem 10, stated for the torus-defect quotient of Chapter 6, Theorem 8(b).
-/

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupTheory

universe w u v

/-- For every field `F` that is infinite, or finite with more than four elements and not with
nine, and for rank-one presentation data whose root indices are exactly a root `α` and its
distinct opposite, the projection from the Steinberg group (relations (A) and (B′)) to the
torus-defect quotient (adding (C)) is a universal central extension. The middle groups of the
competing central extensions lie in `Type w`, a universe independent of those of `F` and of the
root indices. -/
def SteinbergRankOneUniversalStatement : Prop :=
  ∀ (F : Type u) [Field F] {ι : Type v} (D : SteinbergPresentationData ι),
    D.rank = .one →
    (∃ α : ι, D.opposite α ≠ α ∧ ∀ β : ι, β = α ∨ β = D.opposite α) →
    (Infinite F ∨ (4 < Nat.card F ∧ Nat.card F ≠ 9)) →
    IsUniversalCentralExtension.{w} (SteinbergGroup.toTorusDefectQuotient (F := F) D)

end Langlands.Covering.BrylinskiDeligne
