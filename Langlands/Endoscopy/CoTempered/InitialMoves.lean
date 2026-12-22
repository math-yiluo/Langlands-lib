import Langlands.Endoscopy.CoTempered.InitialLanglands
import Langlands.Endoscopy.CoTempered.JacquetRun
import Langlands.Endoscopy.CoTempered.TableDetects
import Langlands.Endoscopy.ECR.ProductJacquet
import Langlands.Representation.Classification.AdjacentUnlinkedSegmentSwapStatement
import Langlands.Representation.Classification.SegmentCenterExponent

/-! # Induction in stages for the two initial Jacquet moves -/

noncomputable section
set_option maxHeartbeats 1400000
namespace Langlands.Endoscopy.CoTempered
open _root_.CategoryTheory Langlands.Endoscopy.Classification ECR InitialLanglands
open Langlands.Classification.SegmentCenter Aubert.General SmoothRep MixedProductTensor
open scoped Classical

universe g r i o w t v k l u
variable {W : Type w} {V : Type t} [Group V] [TopologicalSpace V]
  {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g r,o} K}
  {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} (f : Λ → W)
  {G H : LocalGroup.{g}} {m : HalfMultisegment Λ}
  {E : Type u} [Field E] [TopologicalSpace E]

namespace InitialMoves

/-- Two presentations of the same outer induction functor, with the GL blocks
in the original and transposed orders. -/
structure Pair (L : S.Induced G H (S.opposite m)) (τ : H.Irr.{g,max g r})
    (y d : ℕ) (xs : List (W × ℤ × ℕ)) where
  p : ℕ
  [prime : Fact p.Prime]
  F : PadicField.{g} p
  D : F.TopologicalData
  n : ℕ
  C : D.SegmentProductDatum.{max g r,g} n
  heads : letI := D.topology; C.HasSegmentHeads
  j : ℕ
  bound : j + 1 < C.length
  left : HasCenter (C.segments ⟨j,by have := bound; omega⟩) (-(y : ℝ)/2)
  right : HasCenter (C.segments ⟨j+1,bound⟩) ((1-(d : ℝ))/2)
  long : (C.segments ⟨j,by have := bound; omega⟩).length = y+1
  short : (C.segments ⟨j+1,bound⟩).length = 1
  outer : letI := D.topology
    SmoothRep.{0,g,max g r} ℂ (GeneralLinear n F.Carrier) ⥤ SmoothRep.{0,g,max g r} ℂ G.X
  before : letI := D.topology
    Representation.Equiv (L.ind τ) (outer.obj C.induced).representation
  R : S.Induced G H (S.opposite m)
  order : List.ofFn (reflect S f ∘ R.seg) = xs
  after : letI := D.topology
    let σ := C.shape.adjacentSwap j bound
    Representation.Equiv (outer.obj ((D.normalizedProductInductionFunctor
      (C.shape.permute σ)).obj (fun i => C.blocks (σ i)))).representation (R.ind τ)

/-- A leading block split off by induction in stages at the very parabolic
used for the table coefficient. -/
structure Leading (D : TableJacquetData B E W) (a : B.C.G)
    (L : S.Induced (B.Y.group a) H (S.opposite m)) (τ : H.Irr.{g,max g r})
    (b : W) (d : ℕ) (xs : List (W × ℤ × ℕ)) where
  z : B.C.G
  P : TableLevi B E a z (D.rank b)
  chosen : D.levi a (D.rank b) z = some P
  modulus : letI := LocalGroup.isNonarchimedean (B.Y.group a)
    IsUnimodularModulus P.U P.closed
  simple : (D.seg b d).IsIrreducible
  adm : (D.seg b d).IsAdmissible
  n : HalfMultisegment Λ
  R : S.Induced (B.Y.group z) H (S.opposite n)
  order : List.ofFn (reflect S f ∘ R.seg) = xs
  Y : SmoothRep.{0,g,max g r} ℂ (B.Y.group z).X
  finite : Y.HasFiniteLength
  remaining : Representation.Equiv Y.representation (R.ind τ)
  stages : letI := LocalGroup.isNonarchimedean (B.Y.group a)
    Representation.Equiv (L.ind τ) ((normalizedInductionFunctor P.decomp P.closed).obj
      (pullback P.equiv (externalObj (D.seg b d,Y)))).representation

variable (S)

/-- The comparison maps concern the full inductions and do not depend on a
choice of embedded irreducible. -/
structure Inputs (D : TableJacquetData B E W) : Prop where
  pair : ∀ (a : B.C.G) (H : LocalGroup.{g}) (τ : H.Irr.{g,max g r}) m
    (L : S.Induced (B.Y.group a) H (S.opposite m)) l r b c (y d : ℕ), 2 ≤ d →
    List.ofFn (reflect S f ∘ L.seg) = l ++ (c,(y : ℤ),y+1) :: halfPoint b d :: r →
    Nonempty (Pair f L τ y d (l ++ halfPoint b d :: (c,(y : ℤ),y+1) :: r))
  leading : ∀ (a : B.C.G) (H : LocalGroup.{g}) (τ : H.Irr.{g,max g r}) m
    (L : S.Induced (B.Y.group a) H (S.opposite m)) l b d, 2 ≤ d →
    List.ofFn (reflect S f ∘ L.seg) = halfPoint b d :: l →
    Nonempty (Leading f D a L τ b d l)

end InitialMoves

/-- The initial moves and exact multiplicities on the negative Jacquet lines. -/
def InitialMovesStatement : Prop :=
  ∀ {W : Type w} [DecidableEq W] {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    {Λ : Type l} (S : StandardModules.{g,max g r,l} Λ) (f : Λ → W)
    {E : Type u} [Field E] [TopologicalSpace E] (D : TableJacquetData B E W)
    (T : JacquetTable B W) (A : Equiv.Perm (TableIrr B))
    (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)),
    TableAdmissible B → D.Actual N → InitialMoves.Inputs S f D →
    (∀ b, ∃ L : JacquetRun T b, L.U.symm = A ∧ ∀ d, 2 ≤ d → L.N d = N b d) →
    Moves S f N ∧ ∀ b d, 2 ≤ d → ∀ p q,
      T.jac b d (Finsupp.single p 1) q = N b d (Finsupp.single (A p) 1) (A q)

end Langlands.Endoscopy.CoTempered
