import Langlands.Endoscopy.CoTempered.InitialNested
import Langlands.Endoscopy.CoTempered.InitialOrdering
import Langlands.Representation.Classification.AdjacentUnlinkedSegmentSwapStatement
import Langlands.Representation.Classification.SegmentCenterExponent

/-! # Ordering the initial opposite factors before projection -/

noncomputable section
set_option maxHeartbeats 1400000
namespace Langlands.Endoscopy.CoTempered
open _root_.CategoryTheory Langlands.Endoscopy.Classification Parameter Packet
open Langlands.Classification.SegmentCenter InitialOrdering Induction.BinaryTensor
open scoped Classical

universe g r i o w t v k l
namespace InitialSorting
variable {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {G H : LocalGroup.{g}} {m : HalfMultisegment Λ}

/-- Induction with an arbitrary smooth residual representation. -/
abbrev induced (L : S.Induced G H m) (Y : SmoothRep.{0,g,max g r} ℂ H.X) :=
  L.model.ind (external (product L) Y.representation)

/-- Realizations of an adjacent pair before and after reordering the GL
blocks, using a common outer induction functor. -/
structure Pair (L : S.Induced G H m) (Y : SmoothRep.{0,g,max g r} ℂ H.X)
    (a b : HalfSegment Λ) (xs : List (HalfSegment Λ)) where
  p : ℕ
  [prime : Fact p.Prime]
  F : PadicField.{g} p
  D : F.TopologicalData
  n : ℕ
  C : D.SegmentProductDatum.{max g r,g} n
  heads : letI := D.topology; C.HasSegmentHeads
  j : ℕ
  bound : j + 1 < C.length
  left : HasCenter (C.segments ⟨j,by have := bound; omega⟩) ((a.mid : ℝ)/2)
  right : HasCenter (C.segments ⟨j+1,bound⟩) ((b.mid : ℝ)/2)
  first : (C.segments ⟨j,by have := bound; omega⟩).length = (a.len : ℕ)
  second : (C.segments ⟨j+1,bound⟩).length = (b.len : ℕ)
  outer : letI := D.topology
    SmoothRep.{0,g,max g r} ℂ (GeneralLinear n F.Carrier) ⥤ SmoothRep.{0,g,max g r} ℂ G.X
  before : letI := D.topology
    Representation.Equiv (induced L Y) (outer.obj C.induced).representation
  R : S.Induced G H m
  order : List.ofFn R.seg = xs
  after : letI := D.topology
    let σ := C.shape.adjacentSwap j bound
    Representation.Equiv (outer.obj ((D.normalizedProductInductionFunctor
      (C.shape.permute σ)).obj (fun i => C.blocks (σ i)))).representation (induced R Y)

/-- Only inversions in the given multisegment require a local realization. -/
def Pairs (S : StandardModules.{g,max g r,l} Λ) (G H : LocalGroup.{g})
    (m : HalfMultisegment Λ) (Y : SmoothRep.{0,g,max g r} ℂ H.X) : Prop :=
  ∀ (L : S.Induced G H m) u v a b, List.ofFn L.seg = u ++ a :: b :: v → b.mid < a.mid →
    Nonempty (Pair L Y a b (u ++ b :: a :: v))

variable {W : Type w} {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g r,o} K}

/-- An unsorted induction in stages with its unitary residual factor and
local descriptions of the adjacent GL blocks. -/
structure Raw (S : StandardModules.{g,max g r,l} Λ) (f : Λ → W)
    (G : LocalGroup.{g}) (P : SmoothRep.{0,g,max g r} ℂ G.X) (J : TableIrr B →₀ ℕ)
    (b : W) (y : ℕ) (M : HalfMultisegment Λ) where
  M' : HalfMultisegment Λ
  insert : InitialLanglands.Insert f b y M M'
  a : B.C.G
  L : S.Induced G (B.Y.group a) (S.opposite M')
  Y : SmoothRep.{0,g,max g r} ℂ (B.Y.group a).X
  finite : Y.HasFiniteLength
  adm : Y.IsAdmissible
  unitary : IsUnitarizable Y.representation
  count : ∀ π : (B.Y.group a).Irr.{g,max g r}, J ⟨a,π⟩ =
    SmoothRep.IrreducibleGrothendieckProof.compositionMultiplicity ⟨Y,finite⟩ ((B.Y.group a).model π)
  emb : P.representation.IntertwiningMap (induced L Y)
  injective : Function.Injective emb
  pairs : Pairs S G (B.Y.group a) (S.opposite M') Y

end InitialSorting

/-- For the common-endpoint data an unsorted induction in stages suffices
for the family of maps into the ordered standard inductions. -/
def InitialSortingStatement : Prop :=
  InitialOrderingStatement.{g,r,i,o,w,t,v,k,l} →
  ∀ {W : Type w} {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {f : Λ → W}
    {G : LocalGroup.{g}} {P : SmoothRep.{0,g,max g r} ℂ G.X} {J : TableIrr B →₀ ℕ}
    {b : W} {y : ℕ} {M : HalfMultisegment Λ},
    InitialNested.Nested M → InitialSorting.Raw S f G P J b y M →
    Nonempty (InitialPacking.Ordered S f G P J b y M)

end Langlands.Endoscopy.CoTempered
