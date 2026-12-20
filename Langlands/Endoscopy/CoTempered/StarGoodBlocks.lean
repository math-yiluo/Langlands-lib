import Langlands.Endoscopy.CoTempered.GoodPartValues

/-! # Good-parity blocks in packet coordinates -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil
open scoped Classical

universe u g r i o w t v k
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {D : StarData.{u,g,r,i,o}}

/-- Weil tensor presentations for the good blocks, with the type comparison
for the distinguished GL factor. All identifications use the inducing key. -/
structure StarGoodBlocks (T : StarKeyData D B p) where
  good : (B.P p.residual).bad = 0
  gl : D.factors.a.val = 1
  co : TemperedA (swapRep D.factors.ψ₀)
  block : ∀ j, WeilArthurBlock D.factors.F D.factors.E
    ⟨_, B.C.lPos ((B.P p.residual).block j)⟩ ⟨_, B.C.arthurPos ((B.P p.residual).block j)⟩
  identifies : ∀ j w d a,
    Matrix.trace ((B.block p.residual.G p.residual.field_eq ((B.P p.residual).block j)).val
      ((w,d),a)).val = Matrix.trace ((block j).A.val ((T.field₀.move w,d),a)).val
  trivialDeligne : ∀ j d, (block j).φ.val (1,d) = 1
  dual : ∀ j, IsConjugateSelfDual (match D.factors.lift with
    | none => ConjugationData.untwisted _
    | some s => s.weilData) (wdWeil (artinNorm D.factors.F D.factors.E) (block j).φ)
  parity : ∀ j, matrixConstituents D.factors.ρ = {(block j).base} →
    (B.C.goodType (B.P x).group (p.gl T.j) ↔
      (Even (B.C.arthurDim ((B.P p.residual).block j)) ↔ Even D.b))

namespace StarGoodBlocks
variable {T : StarKeyData D B p} (A : StarGoodBlocks T) {W : Type w}
    (e : W ≃ IrreducibleBasis.{u,0} (weilSubgroup D.factors.F D.factors.E))

/-- Choose common names for the irreducible Weil classes in a family of cases. -/
def label (j : (B.P p.residual).I) : W := e.symm (A.block j).base

/-- Record every occurrence with its full Arthur length. -/
def blocks := ofFamily (A.label e) (fun j => B.C.arthurDim ((B.P p.residual).block j))

end StarGoodBlocks

/-- Realize the data of the good-parity induction at the same packet keys.
In particular the function of a Weil label and a length agrees with the
packet character on every occurrence of that pair. -/
def StarGoodBlocksStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K}, BlockTraceCatalog B →
  ∀ {x : Key K} {p : B.Presentation x} {D : StarData.{u,g,r,i,o}} (T : StarKeyData D B p)
    (A : StarGoodBlocks T) {W : Type w}
    (e : W ≃ IrreducibleBasis.{u,0} (weilSubgroup D.factors.F D.factors.E)),
    ∃ (f : W → ℕ → ℂ) (b : W)
      (degree : ((A.blocks e).map fun z => (e z.1).1.val * z.2).sum = D.factors.n),
      ∃ R : StarCaseRealization
          (⟨D, A.blocks e, f, fun z => (e z).1.val, b, degree, A.gl, A.co⟩ :
            StarCaseData.{u,g,r,i,o,w} W) T,
        R.basis = e.toEmbedding ∧ R.label = A.label e

end Langlands.Endoscopy.CoTempered
