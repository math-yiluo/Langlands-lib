import Langlands.Endoscopy.CoTempered.MixedComponentBranchFamily
import Langlands.Endoscopy.CoTempered.JacquetWordProof
import Langlands.Endoscopy.CoTempered.MixedTableProof
import Langlands.Endoscopy.CoTempered.MixedLabelFamilyProof
import Langlands.Endoscopy.CoTempered.MixedDescentProof
import Langlands.Endoscopy.CoTempered.MixedTailFamilyProof
import Langlands.Endoscopy.CoTempered.MixedGapProof
import Langlands.Endoscopy.CoTempered.MixedEnlargementFamilyProof
import Langlands.Endoscopy.CoTempered.MixedNeighborsProof
import Langlands.Endoscopy.CoTempered.MixedOccurrenceProof
import Langlands.Endoscopy.CoTempered.HNTRunsProof
import Langlands.Endoscopy.CoTempered.MixedPointsProof
import Langlands.Endoscopy.CoTempered.MixedReplacementProof
import Langlands.Endoscopy.CoTempered.MixedCharacterFamilyProof
import Langlands.Endoscopy.CoTempered.MixedEndpointProof
import Langlands.Endoscopy.CoTempered.JacquetCriterionProof
import Langlands.Endoscopy.CoTempered.MixedActionProof
import Langlands.Endoscopy.CoTempered.MixedHeadProof
import Langlands.Endoscopy.CoTempered.MixedRealizationProof
import Langlands.Endoscopy.CoTempered.MixedAubertProof
import Langlands.Endoscopy.Classification.ActsOfALIRProof

/-! # Combining the two endpoint identifications with the same-type comparison -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u g r i o w t v k a l h₀ s₀ y₁ z₁ f j₁ z₂ uc ul

open MixedTail MixedEndpoint PacketTable.Transfers.Operators
namespace MixedMarked

private theorem Embeds.occurs {U : Type w} {J : ℕ → Module.End ℕ (U →₀ ℕ)}
    {d k s : ℕ} {a t : U} (H : Embeds.{u,w,f} J d k s a t) (hd : 2 ≤ d) :
    JacquetWord.applyWord J d k s (atom a) t ≠ 0 := by
  obtain ⟨p,hp,F,T,ρ,x,G,hG,L,b,N,z,m,D,π,hπ,hτ,A,hx,hb,hD,hL,hsub,hex,ha,ht⟩ := H
  rw [← ha,← ht]
  exact (jacquetWord F T ρ x G L b N d k s z D π hπ hτ hd hx hb hD hL hsub).2 A J hex

private theorem labels_of_eq {W : Type w} {S S' : DerivativeSystem.{w,v} W}
    {U : Type o} {τ : S.Rep} (L : U → S'.Rep) (j : U) (c : W) (e : ℕ)
    (hs : S = S') (hτ : HEq τ (L j)) :
    ∃ labels : U → S.Rep, (∀ b, S'.gen (L b) c e = S.gen (labels b) c e) ∧ labels j = τ := by
  cases hs
  exact ⟨L,fun _ => rfl,(eq_of_heq hτ).symm⟩

end MixedMarked
open MixedMarked

set_option maxHeartbeats 5800000 in
theorem mixedComponentBranchFamily : MixedComponentBranchFamilyStatement.{u,g,r,i,o,w,t,v,k,a,l,h₀,s₀,y₁,z₁,f,j₁,z₂,uc,ul} := by
  intro ambient products standard insertion split hatted block operators V grp top K B J Λ S R
    W dec ok c C dual hρ hg x y z p N q H h L A d I T sel M X E U j mark hc self facts group
    factors residual line kept b basis eq shape first second D G
  have sameLine : c.mark.ρ = M.b → c.X.block = C.ρ := by
    intro same
    apply c.blocks.basis.injective
    have src := congrArg (fun δ => matrixConstituents (c.mark.ordinary.weil δ)) (same.trans eq)
    simpa using (c.mark.ordinary.marked.trans c.blocks.gl).symm.trans (src.trans basis.line.source)
  have wd : wdWeil (artinNorm c.X.D.factors.F c.X.D.factors.E) (basis.ρ C.ρ) =
      (basis.ρ C.ρ).val.comp (MonoidHom.inl _ SL₂) := by
    ext w : 1
    let a := (artinNorm c.X.D.factors.F c.X.D.factors.E).diagonal w
    change (basis.ρ C.ρ).val (w,a) = (basis.ρ C.ρ).val (w,1)
    have prod : (w,a) = (w,(1 : SL₂)) * (1,a) := by simp
    rw [prod, map_mul, basis.second, mul_one]
  have compare := split hatted block operators c C X E ⟨sel.occ,j⟩ A hc D.parity D.oldParity
    D.glParity basis.ρ basis.second (wd ▸ basis.line.target) shape facts group D.σ D.hσ
    D.continuous D.split D.ψW D.invariant D.cor D.full T G.inverse D.zero D.singleton D.whole D.plus
  obtain ⟨Y,⟨diag⟩,s,⟨norm⟩,paired,move,inverse⟩ := compare
  have erase : A.U.erase s = e (h.places (.inr (G.good,false))) := by
    have es : T.move.symm (p.component p.flipAll) = s := by rw [← move, AddEquiv.symm_apply_apply]
    exact es ▸ G.erase
  have end₀ : A.J.residual ((B.packet p.residual).label sel.occ) = I.F.quotient sel.j :=
    I.P.dual.injective ((G.inverse₀ _).trans sel.label)
  let tgt : TableIrr B := ⟨(B.P y).group,A.J.ambient ((B.packet x).label (N.matchOcc ⟨sel.occ,j⟩))⟩
  have end₁ : I.run.U.symm tgt = ⟨(B.P x).group,(B.packet x).label (N.matchOcc ⟨sel.occ,j⟩)⟩ := by
    dsimp only [tgt]
    rw [G.read, inverse]
  have endpoints := products standard insertion hc sel M mark factors residual line kept sameLine
    first G.amb tgt end₁ second
  have laws := ambient G.amb
  let Z := I.T.spectrum
  let M₀ := G.amb.mark laws (G.inputs laws)
  have criterion : Z.system.Criterion :=
    jacquetCriterion Z (fun σ b e _ _ => TableOcc.gen_sq I.T.L σ b e) I.T.top
  have values : ∀ b e, (b,e) ∈ c.X.φ₀ → c.X.p₀ b e = Z.system.cotValue I.swap.occ b e := by
    intro b e he
    exact (I.swap.values c.lengthParity b e he).trans
      (congrArg (fun φ => correction φ b e * TableOcc.gen I.T.L I.swap.occ b e) I.swap.param.symm)
  have hi : A.J.residual ((B.packet p.residual).label sel.occ) = A.F.quotient sel.j := by
    rw [G.family]
    exact end₀
  let src : TableIrr B := ⟨(B.P q.residual).group,A.F.quotient sel.j⟩
  have initial : word Z C I.swap.occ src ≠ 0 := by
    unfold src Z
    rw [G.family, sel.positive]
    erw [Finsupp.single_eq_same]
    exact (Nat.factorial_pos _).ne'
  have act := mixedAction mixedHead mixedRealization mixedAubert finiteActionOrder actsOfALIR
    R p N q H h L _ A
  obtain ⟨k₀,b₀,hk,_,hl,_⟩ := act.2.2.2 ⟨sel.occ,j⟩ sel.j hi
  let a₀ : L.Occ := ⟨sel.j,b₀⟩
  have ha : A.J.ambient ((B.packet x).label (N.matchOcc ⟨sel.occ,j⟩)) = A.V.quotient (L.matchOcc a₀) :=
    hk.symm.trans hl
  obtain ⟨unique,others,sign,ext⟩ := mixedTable R I.T.L h L I.E G.ext A.F A.V I.L
    _ c.X.block c.X.D.b G.good G.one A.inner G.diff G.keep G.added G.cover₀ G.cover
  let σ' := I.E.occ sel.j
  let τ := G.ext.occ (L.matchOcc a₀)
  have eqη : tgt = ⟨(B.P y).group,A.V.quotient (L.matchOcc a₀)⟩ := by unfold tgt; rw [ha]
  let data : MixedLabel.FamilyData.{u,g,r,i,o,w,max o t,o,max (r+1) g v,i,o,max g (r+1),g,r,g,r,f}
      c.X C Z I.L dual hρ hg I.swap.occ σ' τ M₀ := {
    criterion := criterion
    values := values
    selfDual := self
    base := I.base
    enlarged := G.enlarged
    T := src
    η := tgt
    temp := MixedTable.temp
    quotient := fun π v => I.E.Head A.F π v ∨ G.ext.Head A.V π v
    unique := unique
    others := others
    residual := ⟨.inl ⟨sel.j,rfl,rfl⟩,A.F.positive _⟩
    ambient := ⟨.inr ⟨L.matchOcc a₀,rfl,eqη⟩,by rw [eqη]; exact A.V.positive _⟩
    first := initial
    second := fun away => (endpoints.2 away).occurs C.hd
    paramτ := (ext a₀).1
    restrict := (ext a₀).2
    top := by
      intro he ht
      rw [eqη]
      exact G.top he ht a₀ hi ha }
  obtain ⟨shift,hdual,hs,_,_,hτ⟩ := mixedLabelFamily mixedReplacement mixedCharacterFamily
    mixedTailFamily mixedEnlargementFamily mixedNeighbors mixedPoints hntRuns mixedOccurrence
    mixedGap mixedEndpoint mixedDescent c.X C Z I.L dual hρ hg I.swap.occ σ' τ M₀ hc data
  obtain ⟨labels,hvalues,hlabel⟩ := labels_of_eq G.ext.occ (L.matchOcc a₀) c.X.block c.X.D.b hs hτ
  refine ⟨⟨Y,diag,T,s,norm,paired,move,inverse,sel.j,hi,_,erase,shift,hdual,
    labels,fun b => (sign b).symm.trans (hvalues b),?_⟩⟩
  intro a he
  rw [A.V.distinct (he.symm.trans ha)]
  exact hlabel

end Langlands.Endoscopy.CoTempered
