import Langlands.Endoscopy.CoTempered.JacquetRecovery
import Langlands.Endoscopy.CoTempered.JacquetTraceRows
import Langlands.Endoscopy.CoTempered.JacquetProduct
import Langlands.Endoscopy.CoTempered.JacquetWeil

/-! # Selection and marking at the recovered inducing occurrence -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open Langlands.LocalFactor CommonClosure JacquetSegments JacquetInsertion
open scoped Classical
universe u g r i o w t v k a l h f q j z s₁ s₂ s₃
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {T : JacquetTable B W}
    {y : Key K} {p : B.Presentation y} {Z : JacquetTarget.{g,r,i,o,w,t,v,k,h} p T.L}
    {A : JacquetRank c.T p} {cat : BlockTraceCatalog B} {N : p.Counts}
    {Q : StarSource (A.inducing cat) S Z.inducing} {δ : Λ} {m n : ℕ}

/-- The packet case at the specified inducing occurrence, together with its
selected summand, the original residual member, and the retained segments. -/
structure JacquetChoice (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀) (T : JacquetTable B W)
    (Z : JacquetTarget.{g,r,i,o,w,t,v,k,h} p T.L) (A : JacquetRank c.T p)
    (N : p.Counts) (Q : StarSource (A.inducing cat) S Z.inducing) (δ : Λ) (m n : ℕ) where
  line : Q.ρ = c.mark.ρ
  parts : c.mark.hnt.m₀ = Q.m₀ + removed δ C.d m n
  below : Below δ C.d Q.m₀
  M : A.Selected R N Q
  b : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok
  E : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} b.blocks T.L
  target : E.occ = Z.occ
  key : b.key = y
  pres : HEq b.pres p
  data : b.X.D = M.Y
  marked : HEq b.mark M.mark
  param : b.X.φ₀ = TableOcc.param T.L Z.occ
  dim : b.X.dim = c.X.dim
  label : b.X.block = c.X.block
  factors : b.X.D.factors = A.factors
  length : b.X.D.b = c.X.D.b
  residual : b.X.D.residual = c.X.D.residual
  generator : HEq b.X.D.eτ c.X.D.eτ
  same : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ↔
    B.C.goodType (B.P b.key).group (b.pres.gl b.T.j)

namespace JacquetChoice

/-- Select the smaller summand after recovering the common tempered pair.
The trace comparison identifies the smaller Weil labels in the original basis. -/
theorem choose (sel : JacquetSelectStatement.{u,g,r,i,o,t,v,k,a,l})
    (trace : JacquetTraceRowsStatement.{u,g,r,i,o,w,t,v,k,a,l,h})
    (target : JacquetTargetStatement.{u,g,r,i,o,w,t,v,k,h,a,l})
    (good : StarGoodBlocksStatement.{u,g,r,i,o,max u 1,t,v,k})
    (range : StandardRange B) (realization : R.Realizes p N)
    (inputs : ExistenceInputs N S Q.ρ c.X.D.factors.a c.X.D.factors.b)
    (line : Q.ρ = c.mark.ρ) (hm : 0 < m)
    (recov : JacquetRecovery.{g,r,l,s₁,s₂,s₃} S
      (c.X.D.inducing.packet.label c.X.D.inducing.occ) ((B.packet Q.key).label Q.occ)
      Q.m₀ δ C.d m n)
    (blocks : ∀ M : A.Selected R N Q, ok M.mark ∧ Nonempty (StarGoodBlocks M.U) ∧
      Nonempty (TemperedBlockLabels T.L (StarFactors.transportNames M.factors c.blocks.basis)
        Z.row.swap.original M.U.field₀))
    (swapped : ∀ j w d, Matrix.trace ((B.block p.residual.G p.residual.field_eq
      ((B.P Z.row.swap.original).block (Z.index j))).val ((w,d),1)).val =
      Matrix.trace ((B.block p.residual.G p.residual.field_eq
        ((B.P p.residual).block j)).val ((w,1),d)).val)
    (retains : JacquetBlocks.Retains c.X.φ₀ (TableOcc.param T.L Z.occ)) :
    Nonempty (JacquetChoice c C T Z A N Q δ m n) := by
  obtain ⟨tail,parts,below⟩ := recov.recover C.hd hm c.mark.hnt.standard₀ Q.standard
  obtain ⟨M⟩ := A.select sel range realization Q inputs c.mark.hnt line tail
  obtain ⟨inRange,⟨G⟩,⟨labels⟩⟩ := blocks M
  have names := (trace (B := B)).2.2 Z G _ labels swapped
  obtain ⟨b,E,occ,key,pres,data,mark,param,dim,label,factors,len,res,gen,same⟩ :=
    target good c T.L Z A M range inRange G names retains
  exact ⟨⟨line,parts,below,M,b,E,occ,key,pres,data,mark,param,dim,label,factors,len,res,gen,same⟩⟩

variable (P : JacquetChoice c C T Z A N Q δ m n)
    {D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L}

/-- Same-type input for the two ambient packets. Only the odd case with
absent GL line requires an induced-product realization. -/
structure Comparison (P : JacquetChoice c C T Z A N Q δ m n)
    (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L) where
  run : JacquetRun T C.ρ
  large : JacquetAmbient c T D
  small : JacquetAmbient P.b T P.E
  laws : large.Laws
  laws' : small.Laws
  first : (large.setting laws).Inputs
  last : (small.setting laws').Inputs
  transport : run.Transport c P.b C D P.E
  product : ¬Even c.X.D.b → (∀ e, (c.X.block,e) ∉ c.X.φ₀) →
    JacquetProduct.Realized.{u,g,r,i,o,w,t,v,k,a,l,f,q,j,z} c P.b C run Q.m₀ δ m n

/-- The marked members compare for the length and order in the chosen string.
The two implications use different derivatives. -/
theorem marks (applyMarks : JacquetMarksStatement.{u,g,r,i,o,w,t,v,k,a,l,h,f,q})
    (word : JacquetWordStatement.{f,q,max (r+1) g v}) (insert : JacquetInsertionStatement.{g,r,l,z,j})
    (H : Comparison.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,j,z} P D)
    (hm : 0 < m) (labels : c.mark.ρ = δ → c.X.block = C.ρ) :
    ∃ (M : JacquetMark.{u,g,r,i,o,w,max o t,o} T.system c.X D.occ)
      (M' : JacquetMark.{u,g,r,i,o,w,max o t,o} T.system P.b.X P.E.occ),
      (C.CaseA → m = C.m → n = (C.t-C.d)/2 → ¬Even c.X.D.b → (∀ e, (c.X.block,e) ∉ c.X.φ₀) →
        ∀ τ, T.system.ascend C.ρ C.d (M.T.dual M.summand) n = some τ → τ = M'.T.dual M'.summand) ∧
      (C.CaseB → m = C.m-1 → n = 0 → T.Previous → ¬Even c.X.D.b → (∀ e, (c.X.block,e) ∉ c.X.φ₀) →
        T.spectrum.prev C.ρ C.d (M.T.dual M.summand) = some (M'.T.dual M'.summand)) := by
  obtain ⟨M,M',ha,hb⟩ := applyMarks word c P.b C T D P.E H.run H.large H.small H.laws H.laws'
    H.first H.last H.transport
  have emb (odd : ¬Even c.X.D.b) (empty : ∀ e, (c.X.block,e) ∉ c.X.φ₀) :=
    JacquetProduct.embedding (b := P.b) (C := C) insert P.M P.data P.line H.run δ m n hm labels
      empty P.parts P.below (H.product odd empty)
  refine ⟨M,M',?_,?_⟩
  · intro h em en; subst m; subst n
    exact ha h emb
  · intro h em en prev; subst m; subst n
    exact hb h prev emb

end JacquetChoice
end Langlands.Endoscopy.CoTempered
