import Langlands.Endoscopy.CoTempered.StarGoodBlocks
import Langlands.Endoscopy.CoTempered.DiagramGamma

/-! # Weil labels and signs of co-tempered good blocks -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MainDiagram
open Langlands.LocalFactor CommonClosure

universe u g r i o t v k

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {D : StarData.{u,g,r,i,o}}

/-- The common conjugation on the Weil group, extended trivially on the two
special linear groups of the Arthur source. -/
def StarFactors.action (F : StarFactors.{u}) :=
  ((weilAction F.lift).prodTrivial SL₂).prodTrivial SL₂

/-- A tensor presentation with the sign prescribed by the classical group.
The test for the distinguished block uses the same sign as the good summands. -/
structure StarTensorData (T : StarKeyData D B p) where
  block : ∀ j, WeilArthurBlock D.factors.F D.factors.E
    ⟨_, B.C.lPos ((B.P p.residual).block j)⟩ ⟨_, B.C.arthurPos ((B.P p.residual).block j)⟩
  identifies : ∀ j w d a,
    Matrix.trace ((B.block p.residual.G p.residual.field_eq ((B.P p.residual).block j)).val
      ((w,d),a)).val = Matrix.trace ((block j).A.val ((T.field₀.move w,d),a)).val
  ε : ℂ
  goodSign : ∀ j, HasParity D.factors.action (block j).A.val ε
  glSign : B.C.goodType (B.P x).group (p.gl T.j) ↔ HasParity D.factors.action D.factors.gl.val ε

/-- Co-temperedness and the common sign give the trivial Deligne actions,
self-duality on the Weil group and the two comparisons of length parity. -/
def StarTensorStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {D : StarData.{u,g,r,i,o}} (T : StarKeyData D B p) (M : StarTensorData T),
    B.Presents x → B.Presents p.residual → x.G.CoTempered x.ψ →
    p.residual.G.CoTempered p.residual.ψ → (B.P p.residual).bad = 0 →
    ∃ A : StarGoodBlocks T, A.block = M.block ∧
      ∀ j k, (A.block j).base = (A.block k).base →
        B.C.arthurDim ((B.P p.residual).block j) % 2 =
        B.C.arthurDim ((B.P p.residual).block k) % 2

end Langlands.Endoscopy.CoTempered
