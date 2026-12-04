import Langlands.Covering.KazhdanPatterson.KPMultisegment
import Langlands.Representation.Aubert.RefinementCuts

/-! # The cuspidal refinement of an ordered genuine multisegment -/

namespace Langlands.KazhdanPatterson.KPMultisegmentOrdering

open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {r : ℕ}
  (d : KPMultisegmentOrdering.{u, v} hn hA K H c D ε r)

/-- Refine each segment degree into the cuspidal ranks of its successive members. -/
abbrev cuspidalRefinement : BlockRefinement d.shape := fun i => (d.segments i).val.shape

/-- Flattening the refinement gives the cuspidal shape of the ordering. -/
@[simp]
theorem flatten_cuspidalRefinement : d.shape.flatten d.cuspidalRefinement = d.cuspidalShape := rfl

/-- The cuspidal refinement includes all the original segment cuts. -/
theorem cuts_subset_cuspidalShape : d.shape.cuts ⊆ d.cuspidalShape.cuts :=
  Aubert.cuts_subset_flatten d.shape d.cuspidalRefinement

end Langlands.KazhdanPatterson.KPMultisegmentOrdering
