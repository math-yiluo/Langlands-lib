import Langlands.Endoscopy.ECR.NegativeExchange
import Langlands.Representation.Classification.LanglandsData
import Langlands.Representation.Classification.SegmentIntegralCoordinates
import Langlands.Representation.Classification.SegmentHeadSupportGeneric

/-! # Induction in stages for transpositions in a negative Jacquet word -/

noncomputable section
set_option maxHeartbeats 1200000
namespace Langlands.Endoscopy.CoTempered
open _root_.CategoryTheory Langlands.Endoscopy.Classification ECR.NegativePacking
open Langlands.PadicField.TopologicalData Langlands.Classification.SegmentHeadSupport

universe g r
namespace InitialTranspositions
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{g} p} {T : F.TopologicalData}

/-- The packed segment with upper endpoint zero. -/
def block (ρ : T.CuspidalDatum.{max g r,g}) (z : ℕ) : T.Segment.{max g r,g} :=
  Segment.ofIntegralInterval ρ (-(z : ℤ)) 0 (by omega)

/-- The next singleton, strictly below zero. -/
def point (ρ : T.CuspidalDatum.{max g r,g}) (i : ℕ) : T.Segment.{max g r,g} :=
  Segment.ofIntegralInterval ρ (-(i : ℤ)-1) (-(i : ℤ)-1) le_rfl

variable {G : LocalGroup.{g}} (X Y Z : SmoothRep.{0,g,max g r} ℂ G.X)

/-- Two products of special segment heads inside a common outer induction. -/
structure Products where
  p : ℕ
  [prime : Fact p.Prime]
  F : PadicField.{g} p
  T : F.TopologicalData
  ρ : T.CuspidalDatum.{max g r,g}
  n : ℕ
  d : T.SegmentProductDatum.{max g r,g} n
  e : T.SegmentProductDatum.{max g r,g} n
  hd : letI := T.topology; d.HasSegmentHeads
  he : letI := T.topology; e.HasSegmentHeads
  outer : letI := T.topology
    SmoothRep.{0,g,max g r} ℂ (GeneralLinear n F.Carrier) ⥤ SmoothRep.{0,g,max g r} ℂ G.X
  before : letI := T.topology
    X.representation.Equiv (outer.obj d.induced).representation
  after : letI := T.topology
    (outer.obj e.induced).representation.Equiv Y.representation

/-- Present the same collection of nested blocks in two orders. -/
structure Nested (A : Multiset ℕ) extends Products X Y where
  left : d.multisegment = A.map (block ρ)
  right : e.multisegment = A.map (block ρ)

/-- A packed segment and a singleton in opposite orders. -/
structure Pair (z i : ℕ) extends Products X Y where
  left : List.ofFn d.segments = [block ρ z, point ρ i]
  right : List.ofFn e.segments = [point ρ i, block ρ z]

/-- A third presentation with a single segment for the union, using the same
exact outer functor as the two orders of the pair. -/
structure Linked (i : ℕ) extends Pair X Y i i where
  exactOuter : letI := T.topology; PreservesShortExact outer
  c : T.SegmentProductDatum.{max g r,g} n
  hc : letI := T.topology; c.HasSegmentHeads
  union : c.multisegment = {block ρ (i+1)}
  fused : letI := T.topology
    (outer.obj c.induced).representation.Equiv Z.representation

/-- The local realizations used in packing, with the remaining factors
absorbed by each outer functor. -/
structure Models (D : Family.{g,max g r} G) : Prop where
  nested : ∀ A z t, Nonempty (Nested (D A ((0,z) :: t)) (D (z ::ₘ A) t) (z ::ₘ A))
  pair : ∀ A z i t, z ≠ i → Nonempty (Pair (D (z ::ₘ A) ((i+1,i+1) :: t))
    (D A ((i+1,i+1) :: (0,z) :: t)) z i)
  linked : ∀ A i t, Nonempty (Linked (D (i ::ₘ A) ((i+1,i+1) :: t))
    (D A ((i+1,i+1) :: (0,i) :: t)) (D ((i+1) ::ₘ A) t) i)

end InitialTranspositions

/-- Actual transpositions, including the kernel in the linked case, from
local realizations by products of special segment heads. -/
def InitialTranspositionsStatement : Prop :=
  ∀ {G : LocalGroup.{g}} {D : Family.{g,max g r} G},
    InitialTranspositions.Models D → Transpositions D

end Langlands.Endoscopy.CoTempered
