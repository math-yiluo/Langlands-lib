import Langlands.Endoscopy.CoTempered.SwapRealization
import Langlands.Endoscopy.CoTempered.ArthurPacketOperatorsProof
import Langlands.Endoscopy.CoTempered.FieldComponentProof
import Langlands.Endoscopy.CoTempered.StarCatalogProof
import Langlands.Endoscopy.CoTempered.SwapLabelsProof
import Langlands.Endoscopy.Classification.IndexParameterProof
import Langlands.Endoscopy.Classification.SignedActionApplicationProof
import Langlands.Endoscopy.Classification.SwapDerivative

/-! # The operator and component comparisons on the same ordered rows -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter PacketCoordinates
universe u t v k i g r o a s z l f b

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}

namespace ArthurPresentation

set_option maxHeartbeats 1800000 in
theorem signed {B : PacketTable.{t,v,k,i,g,r,o} K}
    {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    {A : StarCommonField.{u,g,r,i,o,t,v,k,l} B S} {R : D.Operators}
    {x : Key K} {p : B.Presentation x}
    (H : ArthurPresentation.{u,t,v,k,i,g,r,o,a,l,f,b} A R p) : SignedData R p := by
  obtain ⟨⟨na,h⟩, θ, T, F, ht, hl, hp⟩ := H
  constructor
  · intro c
    obtain ⟨Z, J, _⟩ := h c
    obtain ⟨unit, natural, comp⟩ := arthurPacketRealized Z J
    exact ⟨unit, PacketTable.Transfers.Operators.GenericRealization.translates Z, natural, comp⟩
  · obtain ⟨U,hu⟩ := R.linear.exists_twists p θ T
    refine ⟨U, F, ?_, ?_, hp U hu⟩
    · intro w m
      unfold PacketTable.GeneralLinear.Twists.conjugate
      rw [hu.1]
      exact hl w m
    · rw [hu.1]
      exact ht

end ArthurPresentation

namespace MatchedInductions

private theorem simple (L : LocalSystem.{t,v,k,i,g,r,o,a} V)
    (G : Index (Quadratic V)) (ht : L.TemperedInput G)
    {x : Key K} (hx : x.G.degree ≤ G.degree) (d : (L.table K).Swap x) :
    d.old.MultiplicityFree := by
  apply d.old_simple
  obtain ⟨H, e, ψ⟩ := x
  subst K
  exact fun _ _ he => (ht H hx d.φ d.tempered).2.2.1.1 (Subtype.ext he)

set_option maxHeartbeats 1800000 in
theorem comparison {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    {D : PacketTable.Transfers.{t,v,k,i,g,max g r,o,a} B}
    {I : InfinitesimalData.{t,v,k,s} B.C} {x : Key K} {X : B.AubertRow I x}
    {J : B.Duality} {p : B.Presentation x} {Y : B.AubertRow I p.residual}
    {q : B.Presentation X.swap.original} {R : D.Operators} {h : q.residual = Y.swap.original}
    (H : MatchedInductions.{t,v,k,i,g,r,o,a,s,z} X J p Y q R h)
    (hs : Y.swap.old.MultiplicityFree) (hq : p.t = 1 → SignedData R q) :
    SwapComparison.{t,v,k,i,g,r,o,a,s,z} X J p Y q R h := by
  obtain ⟨e, he, ind, pieces⟩ := H
  have unique (d) (hd : AssignedBy Y J d) : d = e := by
    ext j
    obtain ⟨j', hj⟩ := e.surjective (d j)
    have lab := congrArg (B.packet p.residual).label hj
    rw [he, hd.1] at lab
    have eq := hs (J.injective _ (show J.dual _ (Y.swap.old.label j') =
      J.dual _ (Y.swap.old.label j) from lab))
    exact hj.symm.trans (congrArg e eq)
  refine ⟨?_, hq, ?_⟩
  · intro d hd
    rw [unique d hd]
    exact ind
  · intro one d hd
    rw [unique d hd]
    exact pieces one

end MatchedInductions

set_option maxHeartbeats 3200000 in
theorem swapRealization : SwapRealizationStatement.{u,t,v,k,i,g,r,o,a,s,z,l,f,b} := by
  intro ord V _ _ L G ht U ha hs hv C Λ S A M H
  constructor
  · intro ψ co
    exact PacketTable.AubertFamily.ecr2_of_ordered (L := L) ord starCatalog swapLabels
      ψ co A.M C U M H.duality (H.rows (G.key ψ) le_rfl co) ht ha hs hv
  refine ⟨A.ext, ?_, ?_, ?_, ?_, fun x hx p => (H.operators x hx p).signed, ?_⟩
  · intro Y e w
    obtain ⟨ψ,_⟩ := indexParameter Y
    exact A.M.agrees ⟨Y,e,ψ⟩ w
  · intro b w d a
    rw [← A.rep]
    exact A.C.dual b w d a
  · obtain ⟨ψ, temp, sw⟩ := indexParameter G
    have co : G.CoTempered ψ := ⟨ψ,temp,sw⟩
    obtain ⟨σ, ex, _⟩ := (H.rows (G.key ψ) le_rfl co).exchange
    have hσ := ((fieldComponent starCatalog A.M C (G.key ψ)).2 σ (ex _)).1
    exact fun b => ⟨σ b, hσ b⟩
  · intro σ hσ x hx co
    obtain ⟨τ, ex, comp⟩ := (H.rows x hx co).exchange
    exact (((fieldComponent starCatalog A.M C x).2 τ (ex x)).2 σ hσ).2 _ comp
  · intro σ hσ x hx p co X Y q eq h gl
    have blocks (j) : A.M.Swapped (p.gl (Fin.cast eq j)) (q.gl j) := by
      rw [gl j]
      exact hσ _
    obtain ⟨matchInd, op⟩ := H.pairs x hx p co q eq h blocks
    exact matchInd.comparison
      (MatchedInductions.simple L G ht ((residualBound p).trans hx.bound) Y.swap)
      (fun one => (op one).signed)

end Langlands.Endoscopy.CoTempered
