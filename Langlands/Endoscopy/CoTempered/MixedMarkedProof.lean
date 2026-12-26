import Langlands.Endoscopy.CoTempered.MixedMarked
import Langlands.Endoscopy.CoTempered.JacquetWordProof
import Langlands.Endoscopy.CoTempered.MixedTableProof
import Langlands.Endoscopy.CoTempered.MixedLabelProof
import Langlands.Endoscopy.CoTempered.MixedDescentProof
import Langlands.Endoscopy.CoTempered.MixedTailProof
import Langlands.Endoscopy.CoTempered.MixedGapProof
import Langlands.Endoscopy.CoTempered.MixedEnlargementProof
import Langlands.Endoscopy.CoTempered.MixedNeighborsProof
import Langlands.Endoscopy.CoTempered.MixedOccurrenceProof
import Langlands.Endoscopy.CoTempered.HNTRunsProof
import Langlands.Endoscopy.CoTempered.MixedPointsProof
import Langlands.Endoscopy.CoTempered.MixedReplacementProof
import Langlands.Endoscopy.CoTempered.MixedCharacterProof
import Langlands.Endoscopy.CoTempered.MixedEndpointProof
import Langlands.Endoscopy.CoTempered.JacquetCriterionProof
import Langlands.Endoscopy.CoTempered.MixedActionProof
import Langlands.Endoscopy.CoTempered.MixedHeadProof
import Langlands.Endoscopy.CoTempered.MixedRealizationProof
import Langlands.Endoscopy.CoTempered.MixedAubertProof
import Langlands.Endoscopy.Classification.ActsOfALIRProof

/-! # Recovering the two marked standard quotients -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter MixedReplacement MixedTail MixedEndpoint
open PacketTable.Transfers.Operators
open scoped Classical
universe u g r i o w t v k a l n f h₀
namespace MixedMarked

private theorem Embeds.occurs {U : Type w} {J : ℕ → Module.End ℕ (U →₀ ℕ)}
    {d k s : ℕ} {a t : U} (H : Embeds.{u,w,f} J d k s a t) (hd : 2 ≤ d) :
    JacquetWord.applyWord J d k s (atom a) t ≠ 0 := by
  obtain ⟨p,hp,F,T,ρ,x,G,hG,L,b,N,z,m,D,π,hπ,hτ,A,hx,hb,hD,hL,hsub,hex,ha,ht⟩ := H
  rw [← ha,← ht]
  exact (jacquetWord F T ρ x G L b N d k s z D π hπ hτ hd hx hb hD hL hsub).2 A J hex

private theorem occurs_of_le {U : Type a} {x y : U →₀ ℕ} {m : ℕ} {z : U}
    (hx : x z ≠ 0) (hle : x ≤ m • y) : y z ≠ 0 := by
  intro hy
  have hz := hle z
  rw [Finsupp.smul_apply,hy,smul_zero] at hz
  exact hx (Nat.eq_zero_of_le_zero hz)

private theorem labels_of_eq {W : Type w} {S S' : DerivativeSystem.{w,v} W}
    {U : Type o} {τ : S.Rep} (L : U → S'.Rep) (j : U) (c : W) (e : ℕ)
    (hs : S = S') (hτ : HEq τ (L j)) :
    ∃ labels : U → S.Rep, (∀ b, S'.gen (L b) c e = S.gen (labels b) c e) ∧ labels j = τ := by
  cases hs
  exact ⟨L,fun _ => rfl,(eq_of_heq hτ).symm⟩

end MixedMarked
open MixedMarked

set_option maxHeartbeats 1800000 in
/-- The residual Jacquet occurrence determines an inducing quotient. The
smaller action then gives the ambient quotient and its inner tempered label. -/
theorem mixedMarked : MixedMarkedStatement.{u,g,r,i,o,w,t,v,k,a,l,n,f,h₀} := by
  intro V grp top K B J Λ S R W inst ok c C D' E x y z p N j q H h L dual hg hρ A hc hself D
  let Z := tableSpectrum B D.table.L D.table.code D.table.jac
  let T : TableIrr B := ⟨(B.P q.residual).group,A.J.residual ((B.packet p.residual).label j.1)⟩
  let η : TableIrr B := ⟨(B.P y).group,A.J.ambient ((B.packet x).label (N.matchOcc j))⟩
  let M₀ := D.amb.mark D.laws D.inputs
  have criterion : Z.system.Criterion :=
    jacquetCriterion Z (fun σ b e _ _ => TableOcc.gen_sq D.table.L σ b e) D.table.top
  have values : ∀ b e, (b,e) ∈ c.X.φ₀ → c.X.p₀ b e = Z.system.cotValue D.swap.occ b e := by
    intro b e he
    exact (D.swap.values c.lengthParity b e he).trans
      (congrArg (fun φ => correction φ b e * TableOcc.gen D.table.L D.swap.occ b e) D.swap.param.symm)
  have first : word Z C D.swap.occ T ≠ 0 := D.first.occurs C.hd
  have inducing : ∃ i₀, A.J.residual ((B.packet p.residual).label j.1) = A.F.quotient i₀ := by
    have pos : ∀ z ∈ c.X.φ₀, 0 < z.2 := M₀.blocks ▸ M₀.T.len_pos
    obtain ⟨rule,bound⟩ := mixedTail Z C D.swap.occ D.I D.base criterion D.swap.param
    obtain ⟨hfull,π,μ,hπ,hμ,hparam,_⟩ := mixedCharacter C dual (c.X.block,c.X.D.factors.b) hρ hg
      Z.system D.swap.occ D.base.even pos D.swap.param values criterion rule hc
    obtain ⟨i₀,v,_,he,hv⟩ := D.cover₀ μ hparam T (occurs_of_le first (bound hc hfull π μ hπ hμ))
    have eq : A.J.residual ((B.packet p.residual).label j.1) = v := eq_of_heq (Sigma.mk.inj he).2
    refine ⟨i₀,eq.trans ?_⟩
    exact Classical.byContradiction fun hne => D.positive (eq.symm ▸ A.F.other i₀ v hv hne)
  obtain ⟨i₀,hi⟩ := inducing
  have act := mixedAction mixedHead mixedRealization mixedAubert finiteActionOrder actsOfALIR
    R p N q H h L _ A
  obtain ⟨k₀,b₀,hk,_,hl,_⟩ := act.2.2.2 j i₀ hi
  let a₀ : L.Occ := ⟨i₀,b₀⟩
  have ha : A.J.ambient ((B.packet x).label (N.matchOcc j)) = A.V.quotient (L.matchOcc a₀) :=
    hk.symm.trans hl
  obtain ⟨unique,others,sign,ext⟩ := mixedTable R D.table.L h L D.res D.ext A.F A.V D.I
    _ c.X.block c.X.D.b D.good D.one A.inner D.diff D.keep D.added D.cover₀ D.cover
  let σ' := D.res.occ i₀
  let τ := D.ext.occ (L.matchOcc a₀)
  have eqT : T = ⟨(B.P q.residual).group,A.F.quotient i₀⟩ := by unfold T; rw [hi]
  have eqη : η = ⟨(B.P y).group,A.V.quotient (L.matchOcc a₀)⟩ := by unfold η; rw [ha]
  let U : MixedLabel.Data.{u,g,r,i,o,w,max o t,o,max (r+1) g v,i,o,max g (r+1),g,r,g,r,f}
      c.X C Z D.I dual hρ hg D.swap.occ σ' τ M₀ := {
    criterion := criterion
    values := values
    selfDual := hself
    base := D.base
    enlarged := D.enlarged
    T := T
    η := η
    temp := MixedTable.temp
    quotient := fun π u => D.res.Head A.F π u ∨ D.ext.Head A.V π u
    unique := unique
    others := others
    residual := ⟨.inl ⟨i₀,rfl,eqT⟩,D.positive⟩
    ambient := ⟨.inr ⟨L.matchOcc a₀,rfl,eqη⟩,by rw [eqη]; exact A.V.positive _⟩
    first := first
    second := fun away => (D.second away).occurs C.hd
    paramτ := (ext a₀).1
    restrict := (ext a₀).2
    top := by
      intro he ht
      rw [eqT,eqη]
      exact D.top he ht a₀ hi ha }
  obtain ⟨M,hdual,hs,_,_,hτ⟩ := mixedLabel mixedReplacement mixedCharacter mixedTail mixedEnlargement
    mixedNeighbors mixedPoints hntRuns mixedOccurrence mixedGap mixedEndpoint mixedDescent
    c.X C Z D.I dual hρ hg D.swap.occ σ' τ M₀ hc U
  obtain ⟨labels,hvalues,hlabel⟩ := labels_of_eq D.ext.occ (L.matchOcc a₀) c.X.block c.X.D.b hs hτ
  refine ⟨⟨D.Y,D.diag,D.T,D.s,D.norm,D.paired,D.move,D.inverse,i₀,hi,_,D.erase,M,hdual,
    labels,fun b => (sign b).symm.trans (hvalues b),?_⟩⟩
  intro b hb
  rw [A.V.distinct (hb.symm.trans ha)]
  exact hlabel

end Langlands.Endoscopy.CoTempered
