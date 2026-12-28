import Langlands.Endoscopy.CoTempered.InitialRefine
import Langlands.Endoscopy.CoTempered.InitialJacquetTensor
import Langlands.Representation.Aubert.General.AlternatingOperator

/-! # From nested parabolics to the projection of the ascent word -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification GeneralLinear SmoothRep Aubert.General InitialPrefix
open StarTableQuotient InitialFiber _root_.Topology
open _root_.CategoryTheory
open scoped Classical Pointwise
universe t v k i g r o w u h
set_option maxHeartbeats 3500000

namespace InitialOrdered
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} {E : Type u} [Field E] [TopologicalSpace E]

/-- A parabolic of the original ambient group with prescribed tensor models. -/
structure Layer (q : TableIrr B) where
  H : B.C.G
  P : Subgroup (B.Y.group q.1).X
  M : Subgroup (B.Y.group q.1).X
  U : Subgroup (B.Y.group q.1).X
  split : IsSemidirectDecomposition P M U
  closed : IsClosed (U : Set (B.Y.group q.1).X)
  full : letI := LocalGroup.isNonarchimedean (B.Y.group q.1)
         let X := (jacquetFunctor split closed).obj ((B.Y.group q.1).model q.2)
         X.HasFiniteLength ∧ X.IsAdmissible
  model : B.S.Irr H → SmoothRep.{0,g,r} ℂ M
  simple : ∀ τ, (model τ).IsIrreducible

variable {q : TableIrr B}

def Layer.stage (A : Layer q) : InitialFlag.Stage B :=
  letI := LocalGroup.isNonarchimedean (B.Y.group q.1)
  ⟨A.H,A.M,⟨_,A.full.1⟩,A.model,A.simple⟩

/-- The first cut uses the table parabolic itself. -/
structure First (D : TableJacquetData B E W) (b : W) (d : ℕ) (Z : Layer q) where
  chart : Z.M ≃ₜ* GeneralLinear (D.rank b) E × (B.Y.group Z.H).X
  chosen : D.levi q.1 (D.rank b) Z.H = some ⟨Z.P,Z.M,Z.U,Z.split,Z.closed,chart⟩
  limit : Jacquet.Localization.IsLimitOfCompactSubgroups Z.U
  finite : letI := LocalGroup.isNonarchimedean (B.Y.group q.1)
           PreservesFiniteLength (jacquetFunctor.{g,r} Z.split Z.closed)
  models : ∀ τ, Nonempty (Z.model τ ≅ SmoothRep.pullback chart
    (MixedProductTensor.externalObj (D.seg b d,(B.Y.group Z.H).model τ)))

/-- Geometric data of adjoining one more GL block to the parabolic. -/
structure Further (D : TableJacquetData B E W) (b : W) (d : ℕ) (A Z : Layer q) where
  L : TableLevi B E A.H Z.H (D.rank b)
  chosen : D.levi A.H (D.rank b) Z.H = some L
  closed : IsClosed (A.M : Set (B.Y.group q.1).X)
  par : Z.P ≤ A.P
  levi : Z.M ≤ A.M
  product : (Z.U : Set (B.Y.group q.1).X) = ((A.M ⊓ Z.U : Subgroup _) : Set (B.Y.group q.1).X) * (A.U : Set (B.Y.group q.1).X)
  continuous : Continuous A.split.projection
  inner : IsSemidirectDecomposition (Z.P.subgroupOf A.M) (Z.M.subgroupOf A.M) (Z.U.subgroupOf A.M)
  limit : Jacquet.Localization.IsLimitOfCompactSubgroups (Z.U.subgroupOf A.M)
  finite : letI := LocalGroup.isNonarchimedean (B.Y.group q.1)
           letI := closed.locallyCompactSpace
           PreservesFiniteLength (jacquetFunctor.{g,r} inner (Z.closed.preimage continuous_subtype_val))
  G : LocalGroup.{h}
  ξ : G.Irr.{h,r}
  outer : A.M ≃ₜ* G.X × (B.Y.group A.H).X
  radical : Z.U.subgroupOf A.M ≃ₜ* L.U
  next : Z.M ≃ₜ* G.X × L.M
  rad : ∀ v : Z.U.subgroupOf A.M, outer v = (1,(radical v : (B.Y.group A.H).X))
  lev : ∀ a : Z.M, outer (Subgroup.inclusion levi a) = ((next a).1,((next a).2 : (B.Y.group A.H).X))
  H : LocalGroup.{g}
  gl : Z.M ≃ₜ* GeneralLinear (D.rank b) E × H.X
  align : ∀ a, next (gl.symm (a,1)) = (1,L.equiv.symm (a,1))
  residual : ∀ π : B.S.Irr A.H, let J := jacquet L ((B.Y.group A.H).model π)
             J.HasFiniteLength ∧ J.IsAdmissible
  before : ∀ π, Nonempty (A.model π ≅ (pack outer (G.model ξ)).obj ((B.Y.group A.H).model π))
  after : ∀ τ, Nonempty (Z.model τ ≅ (pack next (G.model ξ)).obj (datum L (D.seg b d) τ))

/-- A nonempty nested sequence with the zero cuts first. -/
inductive Flag (D : TableJacquetData B E W) (q : TableIrr B) (b : W) (m : ℕ) : ℕ → Layer q → Prop where
  | first {Z : Layer q} : First D b (2 * (1 - m) + 1) Z → Flag D q b m 1 Z
  | further {n : ℕ} {A Z : Layer q} : Flag D q b m n A →
      Further.{t,v,k,i,g,r,o,w,u,h} D b (2 * (n + 1 - m) + 1) A Z → Flag D q b m (n+1) Z

end InitialOrdered
open InitialOrdered

/-- A nested geometric realization of the ordered parabolics suffices for
the projection, using only the actual table and the single-cut results. -/
def InitialOrderedStatement : Prop :=
  StarCuspidalSliceStatement.{u,g,max g r} → StarProductQuotientStatement.{u,g,max g r} →
  StarTensorLabelsStatement.{t,v,k,i,g,max g r,o,u} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ {W : Type w} (D : TableJacquetData B E W) (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)),
      D.Tower → D.Actual N → ∀ (q : TableIrr B) [SecondCountableTopology (B.Y.group q.1).X]
      (b : W), 0 < D.rank b → (∀ d, 0 < d → (D.seg b d).IsIrreducible ∧
        IsSupercuspidal (D.seg b d).representation) → ∀ (m y : ℕ) (Z : Layer q),
      InitialOrdered.Flag.{t,v,k,i,g,max g r,o,w,u,h} D q b m (m+y) Z →
      letI := LocalGroup.isNonarchimedean (B.Y.group q.1)
      IsUnimodularModulus Z.U Z.closed →
      ∀ (a : B.S.Irr Z.H) (Y : SmoothRep.{0,g,max g r} ℂ (B.Y.group q.1).X),
      ((normalizedInductionFunctor Z.split Z.closed).obj (Z.model a)).representation.Equiv Y.representation →
      Nonempty (JacquetProjection.Data q.2 (ascentJacquet N b m y (Finsupp.single q 1)) ⟨Z.H,a⟩ Y)

end Langlands.Endoscopy.CoTempered
