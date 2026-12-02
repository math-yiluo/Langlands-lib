import Langlands.Covering.KazhdanPatterson.TypeASteinberg
import Langlands.GroupTheory.UniversalCentralExtension
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The universal central extension of `SL₂(F)`

The case `SL₂` of R. Steinberg, *Lectures on Chevalley Groups*, Chapter 7, Theorem 10,
printed p. 49 (PDF p. 62): the rank-one Steinberg group, projected onto `SL₂(F)` by the upper
and lower transvections, is a universal central extension when `F` is infinite, or finite with
more than four elements and not with nine. This file states the proposition and does not
prove it.
-/

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupTheory Langlands.KazhdanPatterson

universe w u

/-- For every field `F` that is infinite, or finite with more than four elements and not with
nine, the projection `typeASteinbergProjection 1 F` of the rank-one Steinberg group (relations
(A) and (B′)) onto `SL₂(F)` is a universal central extension. The middle groups of the competing
central extensions lie in `Type w`, a universe independent of that of `F`. -/
def TypeARankOneUniversalCentralExtensionStatement : Prop :=
  ∀ (F : Type u) [Field F], (Infinite F ∨ (4 < Nat.card F ∧ Nat.card F ≠ 9)) →
    IsUniversalCentralExtension.{w} (typeASteinbergProjection 1 F)

end Langlands.Covering.BrylinskiDeligne
