import Langlands.Endoscopy.CoTempered.MixedModels
import Langlands.Endoscopy.CoTempered.MixedInducing
import Langlands.Endoscopy.CoTempered.MixedExpansionProof
import Langlands.Endoscopy.CoTempered.JacquetBasis
import Langlands.Endoscopy.CoTempered.InitialWeilMatchProof
import Langlands.Endoscopy.CoTempered.InitialTensorProof
import Langlands.Endoscopy.CoTempered.StarShapeProof
import Langlands.Endoscopy.CoTempered.JacquetBlockProof
import Langlands.Endoscopy.CoTempered.SegmentZetaProof
import Langlands.Endoscopy.Parameter.DirectSumLProof
import Langlands.Endoscopy.Parameter.WeilSpectrumProof
import Langlands.Endoscopy.Parameter.SimConjCancelProof

/-! # The marked smaller member over a fixed inducing occurrence -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u g r i o w t v k a l s y z
set_option maxHeartbeats 3000000

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {b : Λ}

/-- Transport the line test to any family with the same Weil coordinates. -/
def JacquetBasisA.toLine (H : JacquetBasisA c C b) {Δ : Multiset (W × ℤ × ℕ)}
    (G : JacquetGamma.Family c.X.D.factors c.X.φ₀ Δ)
    (ht : G.τ = H.τ) (hm : G.m = H.m) (hr : HEq G.ρ H.ρ) :
    JacquetGamma.Line G c.X.block C.ρ := by
  obtain ⟨τ,m,ρ,_,_,_,_,_,_⟩ := G
  change τ = H.τ at ht
  change m = H.m at hm
  change HEq ρ H.ρ at hr
  subst m τ
  obtain rfl := eq_of_heq hr
  refine ⟨H.σ,?_,H.trivial,H.temp,H.temp',?_,?_,H.simple,H.line.simple,?_⟩
  · have h := H.conjugate
    change H.τ = _
    generalize c.X.D.factors.lift = q at h ⊢
    cases q <;> exact h
  · have h := H.self
    generalize c.X.D.factors.lift = q at h ⊢
    cases q <;> exact h
  · have h := H.line.self
    generalize c.X.D.factors.lift = q at h ⊢
    cases q <;> exact h
  · exact (initialWeilMatch c.blocks.basis H.simple H.line.simple H.label H.line.target).trans eq_comm

namespace MixedMember

/-- The comparison theorems used after the inducing occurrence is known. -/
structure Preparation : Prop where
  inducing : MixedInducingStatement.{u,g,r,i,o,w,t,v,k,a,l}
  models : MixedModelsStatement.{u,g,r,i,o,w,t,v,k,a,l,s,y,z}
  standard : MixedStandardStatement.{u,g,r,i,o,w,t,v,k,a,l,s,y,z}
  member : MixedMemberStatement.{u,g,r,i,o,w,t,v,k,a,l,s,y,z}

/-- A marked summand with the same residual data and the actual paired map.
The hatted block is expressed in the original Weil coordinates. -/
structure Prepared {x : Key K} {p : B.Presentation x} {N : p.Counts}
    {d : (B.packet p.residual).Occ} (M : Input.{u,g,r,i,o,w,t,v,k,a,l,s,y,z} c C p N d)
    (U : c.blocks.WeilFamily) where
  j : N.Summand ((B.packet p.residual).label d)
  X : StarData.{u,g,r,i,o}
  T : StarKeyData X B p
  mark : StarMarked R S T N ⟨d,j⟩
  paired : X.I.act.IntertwiningMap X.I.act
  E : MixedGamma.Expansion c.X C X
  factors : X.factors = M.factors
  kept : mark.hnt.m₀ = M.m
  operator : HEq paired (R.blockOp p T.one T.j p.flipAll ((B.packet p.residual).toSupport d)).selfMap
  residual : X.residual = c.X.D.residual
  generator : HEq X.eτ c.X.D.eτ
  key : mark.ordinary.key = c.mark.ordinary.key
  occ : HEq mark.ordinary.occ c.mark.ordinary.occ
  line : mark.ρ = c.mark.ρ
  shape : SimConj (fun t => (E.A.val t).val) (arthurBlock (U.rep C.ρ) (C.d - 1).toPNat' 2)
  maps : ∀ A : StarMaps X, A.paired = paired → StarAt R p N ⟨d,j⟩ T A

set_option maxHeartbeats 6500000 in
/-- Keep the prescribed inducing occurrence and any extra product coordinates
supplied with its standard data. No multiplicity bound on the packet is used. -/
theorem prepare (lem : Preparation.{u,g,r,i,o,w,t,v,k,a,l,s,y,z})
    (hc : C.CaseC) {names : MixedKeys.Names c} {dual : W → W}
    {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    (P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg)) (N : P.p.Counts)
    (fixed : ∀ z ∈ c.X.φ₀, dual z.1 = z.1)
    (pres : B.Presents c.pres.residual) (small : B.Presents P.p.residual)
    (U : c.blocks.WeilFamily) (infinitesimal : JacquetGamma.Infinitesimal c.X.D.factors)
    (label : matrixConstituents (c.mark.ordinary.weil b) = {c.blocks.basis C.ρ})
    (catalog : ∀ j, (∃ n, (j,n) ∈ c.X.φ₀) → ∀ (l m : ℕ+) w (d a : SL₂),
      Matrix.trace ((B.block P.p.residual.G P.p.residual.field_eq (names.block (j,l,m))).val
        ((w,d),a)).val = Matrix.trace (arthurBlock (U.rep j) l m
          ((((c.T.field.atRank P.change.same).atRank P.p.same).move w,d),a)))
    (d : (B.packet P.p.residual).Occ)
    (Q : Input.{u,g,r,i,o,w,t,v,k,a,l,s,y,z} c C P.p N d → Prop)
    (supply : ∀ ψ : ARep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E)
        P.p.residual.G.degree,
      (∃ ψ₀, aClassOf ψ₀ = P.p.residual.ψ.val ∧ ∀ w d a,
        Matrix.trace (ψ₀.val ((w,d),a)).val = Matrix.trace
          (ψ.val ((((c.T.field.atRank P.change.same).atRank P.p.same).move w,d),a)).val) →
      ∃ M : Input.{u,g,r,i,o,w,t,v,k,a,l,s,y,z} c C P.p N d,
        M.dim = c.X.dim ∧ HEq M.ρ U.rep ∧ M.ψ = ψ ∧ Q M) :
    ∃ M : Input.{u,g,r,i,o,w,t,v,k,a,l,s,y,z} c C P.p N d, Q M ∧ Nonempty (Prepared M U) := by
  let H := JacquetBasisA.ofFamily (C := C) U pres infinitesimal label
  obtain ⟨ψ,param,blocks,n,A,conj⟩ := lem.inducing c C hc names dual hρ hg P small U.rep U.trivial catalog
  obtain ⟨M,dim,rep,par,hQ⟩ := supply ψ param
  refine ⟨M,hQ,?_⟩
  obtain ⟨j,X,T,mark,paired,factors,_,res,gen,line,kept,key,occ,op,maps⟩ :=
    (lem.member c C hc P.p N d M dual hρ hg fixed).2.2
  suffices hex : ∃ E : MixedGamma.Expansion c.X C X,
      SimConj (fun t => (E.A.val t).val) (arthurBlock (U.rep C.ρ) (C.d - 1).toPNat' 2) by
    obtain ⟨E,shape⟩ := hex
    exact ⟨⟨j,X,T,mark,paired,E,factors,kept,op,res,gen,key,occ,line,shape,maps⟩⟩
  clear hQ kept op res gen key occ line maps mark
  have make := lem.models simConjCancel directSumL starShape lem.standard c C hc P.p N d M X
    factors pres dim
  rcases M with ⟨_,_,_,_,_,_,_,_,_,ψ',_,_,_,_,_,_,_,m,σ,_,_,_,_⟩
  change m = c.X.dim at dim
  change HEq σ U.rep at rep
  change ψ' = ψ at par
  subst m ψ'
  obtain rfl := eq_of_heq rep
  have family := make U.trivial (fun j w => U.agrees j w 1) infinitesimal H.τ H.first H.gl
  obtain ⟨D,_,hk,ha⟩ := family (fun G => H.toLine G) blocks A conj
  obtain ⟨E,ek,ea⟩ := mixedExpansion initialTensor WeilSpectrumProof.weilSpectrumStatement_holds
    jacquetBlock segmentZeta c.X C X hc D
  refine ⟨E,?_⟩
  have he : E.k = n := ek.trans hk
  clear hk
  subst n
  rw [eq_of_heq (ea.trans ha)]
  exact conj

end MixedMember
end Langlands.Endoscopy.CoTempered
