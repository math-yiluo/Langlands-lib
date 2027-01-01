import Langlands.Endoscopy.Tempered.SplitBCSignedLiftStatement
import Langlands.Endoscopy.Classification.TensorCatalog
import Langlands.Endoscopy.Classification.ProperInduction
import Langlands.Endoscopy.Packet.ComponentProjection

/-! # Components for signed permutations of direct sums in GL slots -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet CoTempered Parameter Parameter.LocalKind
open scoped Classical
universe u v w i g r o h

/-- The widths refer to the original GL factors, including reducible parameters.
The index zero is adjacent to the residual group. -/
structure GroupedLevi {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) where
  residual : Key K
  t : ℕ
  gl : Fin t → Multiset B.C.Block
  levi : x.G.ProperLevi
  group_eq : levi.residual = residual.G
  widths : levi.blocks = List.ofFn fun j => B.C.dimension (gl j)
  blocks : (B.P x).blocks = (B.P residual).blocks + (∑ j, gl j) +
    (∑ j, gl j).map B.C.dualConj

namespace GroupedLevi
variable {C : ECR.Catalog.{u,v,w}} (P R : ECR.Parameter.{u,v,w,i} C)

/-- A representative at one occurrence of the class, or zero for a missing class. -/
def atom (b : C.Block) : A P.I :=
  if h : ∃ j, P.block j = b then e h.choose else 0

/-- Contribution of one flip, counted with multiplicities. -/
def slot (X : Multiset C.Block) : A P.I := (X.map (atom P)).sum

/-- Read residual coordinates by their classes in the ambient parameter. -/
def readResidual : A R.I →ₗ[ZMod 2] A P.I where
  toFun s := ∑ k, s k • atom P (R.block k)
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, mul_smul]

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} (p : GroupedLevi B x)

abbrev width (j : Fin p.t) := B.C.dimension (p.gl j)

/-- The residual component together with the flipped GL factors. -/
def vector (f : Fin p.t → ZMod 2) (s : A (B.P p.residual).I) : A (B.P x).I :=
  readResidual (B.P x) (B.P p.residual) s + ∑ j, f j • slot (B.P x) (p.gl j)

end GroupedLevi

open GroupedLevi

/-- Descent, occurrence independence and the signed product law for whole GL factors. -/
def GroupedComponentStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} (p : GroupedLevi B x)
    {V : Type h} [Group V] [TopologicalSpace V]
    {τ : ∀ b, ARep nonarchimedean V (B.C.dim b)} (_M : B.TensorCatalog τ)
    (_A : PacketCoordinates B), B.Presents x → B.Presents p.residual → x.G.Tempered x.ψ →
    let P := B.P x
    let R := B.P p.residual
    p.residual.G.Tempered p.residual.ψ ∧ p.residual.G.Smaller x.G ∧
    (∀ j, 0 < p.width j ∧ p.width j < x.G.degree ∧ ∀ b ∈ p.gl j, B.C.arthurDim b = 1) ∧
    (∀ b ∈ P.blocks, B.C.goodType P.group b ↔ ∃ k, P.block k = b) ∧
    (∀ k, P.family.centralRelations.mkQ (atom P (P.block k)) = P.family.gen k) ∧
    (∀ X, slot P (X.map B.C.dualConj) = slot P X) ∧
    (∃ ι : R.family.Full →ₗ[ZMod 2] P.family.Full, ∀ s,
      ι (R.family.centralRelations.mkQ s) = P.family.centralRelations.mkQ (readResidual P R s)) ∧
    (∀ keep : R.I ↪ P.I, (∀ k, P.block (keep k) = R.block k) → ∀ s,
      P.family.centralRelations.mkQ (readResidual P R s) =
        P.family.centralRelations.mkQ (BlockProjection.pad keep s)) ∧
    ∀ D : SignedBlocks p.width,
      signedAction (Multiset.map B.C.dualConj) D.perm D.sign p.gl = p.gl →
      ∀ f s s', p.vector (fun j => D.sign j + f (D.perm j)) (s + s') =
        p.vector D.sign s + p.vector f s'

end Langlands.Endoscopy.Tempered

