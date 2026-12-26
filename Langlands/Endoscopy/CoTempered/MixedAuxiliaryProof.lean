import Langlands.Endoscopy.CoTempered.MixedAuxiliary
import Langlands.Endoscopy.CoTempered.MixedSourceProof
import Langlands.Endoscopy.CoTempered.MixedMemberProof
import Langlands.Endoscopy.CoTempered.MixedExpansionProof
import Langlands.Endoscopy.CoTempered.MixedPrepared
import Langlands.Endoscopy.CoTempered.JacquetBlockProof
import Langlands.Endoscopy.CoTempered.SegmentZetaProof
import Langlands.Endoscopy.Parameter.DirectSumLProof
import Langlands.Endoscopy.Parameter.WeilSpectrumProof

/-! # Constructing the smaller member and identifying its mixed factor -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u g r i o w t v k a l h y₁ z₁

private theorem auxiliaryTrivial {W : Type w} {F : StarFactors.{u}} {m n : W → ℕ}
    {σ : ∀ b, LRep nonarchimedean (weilSubgroup F.F F.E) (m b)}
    {ρ : ∀ b, LRep nonarchimedean (weilSubgroup F.F F.E) (n b)}
    (hm : m = n) (hρ : HEq σ ρ) (h : ∀ b (x : SL₂), (σ b).val (1,x) = 1) :
    ∀ b (x : SL₂), (ρ b).val (1,x) = 1 := by
  subst n
  obtain rfl := eq_of_heq hρ
  exact h

set_option maxHeartbeats 1800000 in
/-- Keep the selected standard data together with any additional condition
on the source, such as the coordinates of the ordered negative product. -/
def MixedAuxiliary.OfSource : Prop :=
  MixedInducingStatement.{u,g,max g r,i,o,w,t,v,k,a,l} →
  MixedModelsStatement.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁} →
  SimConjCancelStatement.{u,0} → StarShapeStatement.{u,g,max g r,i,o,w,t,v,k} →
  InitialTensorStatement.{u,u,w} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀), C.CaseC →
    ∀ {names : MixedKeys.Names c} {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
      (P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg)) (N : P.p.Counts),
    (∀ z ∈ c.X.φ₀, dual z.1 = z.1) →
    ∀ (b : Λ) (ρ : ∀ j, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (c.X.dim j))
      (H : JacquetBasisA c C b), H.m = c.X.dim → HEq H.ρ ρ →
    (∀ j w, Matrix.trace ((ρ (c.blocks.label j)).val (w, 1)).val =
      Matrix.trace ((c.blocks.block j).φ.val (w, 1)).val) →
    (∀ b, (∃ n, (b, n) ∈ c.X.φ₀) → ∀ (l m : ℕ+) w (d a : SL₂),
      Matrix.trace (((L.table K).block P.p.residual.G P.p.residual.field_eq (names.block (b,l,m))).val
        ((w,d),a)).val = Matrix.trace (arthurBlock (ρ b) l m
          ((((c.T.field.atRank P.change.same).atRank P.p.same).move w,d),a))) →
    ∀ {z d : Key K} (I : MixedSelect.Input.{u,g,max g r,i,o,w,t,v,k,a,l,h} c C dual hρ hg
        P.p.residual P.q.residual z d)
    (Q : ∀ (A : MixedSelect.Selected I),
      MixedMember.Input.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁} c C P.p N A.occ → Prop),
    (∀ (ψ : ARep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) P.p.residual.G.degree),
    (∃ ψ₀, aClassOf ψ₀ = P.p.residual.ψ.val ∧ ∀ w d a,
      Matrix.trace (ψ₀.val ((w,d),a)).val = Matrix.trace
        (ψ.val ((((c.T.field.atRank P.change.same).atRank P.p.same).move w,d),a)).val) →
    ∃ (A : MixedSelect.Selected I) (J : MixedMember.Input.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁}
      c C P.p N A.occ), J.dim = c.X.dim ∧ HEq J.ρ ρ ∧ J.ψ = ψ ∧ Q A J) →
    ∃ (A : MixedSelect.Selected I)
      (J : MixedMember.Input.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁} c C P.p N A.occ)
      (s : N.Summand (((L.table K).packet P.p.residual).label A.occ))
      (X : StarData.{u,g,max g r,i,o}) (T : StarKeyData X (L.table K) P.p)
      (mark : StarMarked (L.ops K) S T N ⟨A.occ,s⟩) (paired : X.I.act.IntertwiningMap X.I.act)
      (E : MixedGamma.Expansion c.X C X),
      Q A J ∧ X.factors = J.factors ∧ mark.hnt.m₀ = J.m ∧
      HEq paired ((L.ops K).blockOp P.p T.one T.j P.p.flipAll
        (((L.table K).packet P.p.residual).toSupport A.occ)).selfMap ∧
      X.residual = c.X.D.residual ∧ HEq X.eτ c.X.D.eτ ∧
      mark.ordinary.key = c.mark.ordinary.key ∧ HEq mark.ordinary.occ c.mark.ordinary.occ ∧
      mark.ρ = c.mark.ρ ∧
      SimConj (fun t => (E.A.val t).val) (arthurBlock (ρ C.ρ) (C.d - 1).toPNat' 2) ∧
      ∀ M : StarMaps X, M.paired = paired → StarAt (L.ops K) P.p N ⟨A.occ,s⟩ T M

set_option maxHeartbeats 5500000 in
theorem mixedAuxiliaryOfSource : MixedAuxiliary.OfSource.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁} := by
  intro inducing models cancel shape tensor V grp top L K Λ S W inst ok c C hc names dual hρ hg P N
    fixed b ρ H hm hr traces catalog z d I Q supply
  have trivial := auxiliaryTrivial (F := c.X.D.factors) hm hr H.second
  -- Recover the inducing parameter and the hatted mixed block in one catalog.
  have makeParam := inducing c C hc names dual hρ hg P (L.presents K P.p.residual)
  have applyParam := makeParam ρ trivial
  have result := applyParam catalog
  obtain ⟨ψ,param,blocks,n,A,conj⟩ := result
  have selected := supply ψ param
  obtain ⟨sel,marked⟩ := selected
  obtain ⟨J,hJ⟩ := marked
  obtain ⟨dim,rep,par,extra⟩ := hJ
  refine ⟨sel,J,?_⟩
  have member := mixedMember c C hc P.p N sel.occ J dual hρ hg fixed
  obtain ⟨s,witness⟩ := member.2.2
  obtain ⟨X,more⟩ := witness
  obtain ⟨T,rest⟩ := more
  obtain ⟨mark,lift⟩ := rest
  obtain ⟨paired,properties⟩ := lift
  obtain ⟨factors,_,res,gen,line,kept,key,label,op,maps⟩ := properties
  refine ⟨s,X,T,mark,paired,?_⟩
  suffices built : ∃ E : MixedGamma.Expansion c.X C X,
      SimConj (fun t => (E.A.val t).val) (arthurBlock (ρ C.ρ) (C.d - 1).toPNat' 2) by
    obtain ⟨E,he⟩ := built
    exact ⟨E,extra,factors,kept,op,res,gen,key,label,line,he,maps⟩
  clear extra kept op res gen key label line maps
  -- The dimensions, Weil representatives and parameter agree by the source theorem.
  have makeModel := models cancel directSumL shape mixedStandard c C hc P.p N sel.occ J X factors
  have make := makeModel (L.presents K c.pres.residual) dim
  rcases J with ⟨_,_,_,_,_,_,_,_,_,ψ',_,_,_,_,_,_,_,m,σ,_,_,_,_⟩
  change m = c.X.dim at dim
  change HEq σ ρ at rep
  change ψ' = ψ at par
  subst m ψ'
  have es := eq_of_heq rep
  subst σ
  have family := make trivial traces H.infinitesimal H.τ H.first H.gl
  have model := family (fun G ht hG hσ => H.toLine G ht (hG.trans hm.symm) (hσ.trans hr.symm))
    blocks A conj
  obtain ⟨M,modelData⟩ := model
  obtain ⟨_,mk,ma⟩ := modelData
  have expanded :=
    mixedExpansion tensor WeilSpectrumProof.weilSpectrumStatement_holds jacquetBlock segmentZeta
      c.X C X hc M
  obtain ⟨E,prop⟩ := expanded
  obtain ⟨ek,ea⟩ := prop
  refine ⟨E,?_⟩
  have he : E.k = n := ek.trans mk
  clear mk
  subst n
  have ha := eq_of_heq (ea.trans ma)
  rw [ha]
  exact conj

set_option maxHeartbeats 5500000 in
theorem mixedAuxiliary : MixedAuxiliaryStatement.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁} := by
  intro inducing models cancel shape tensor ind V grp top L K Λ S W inst ok c C hc packet range cat
    names dual hρ hg P N fixed realizes existence b size ρ H hm hr traces catalog z d I group td
    outside orders
  have aux := mixedAuxiliaryOfSource.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁} inducing models cancel
    shape tensor L c C hc P N fixed b ρ H hm hr traces catalog I (fun _ _ => True)
  have source := mixedSource.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁} ind L c C hc packet range cat P N
    realizes existence
  refine Exists.elim (aux ?supply) (fun A h => ?_)
  case supply =>
    intro ψ param
    have fromOrder := @source ψ param b size ρ z d
    have select := fromOrder I group td outside
    obtain ⟨A,J,hd,hρ,hψ⟩ := select orders
    exact ⟨A,J,hd,hρ,hψ,trivial⟩
  · obtain ⟨_,s,X,T,mark,paired,E,_,_,_,rest⟩ := h
    exact ⟨A,s,X,T,mark,paired,E,rest⟩

end Langlands.Endoscopy.CoTempered
