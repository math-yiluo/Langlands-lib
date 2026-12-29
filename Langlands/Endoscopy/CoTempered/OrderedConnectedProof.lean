import Langlands.Endoscopy.CoTempered.OrderedConnected
import Langlands.Endoscopy.Classification.MultiplicativeActionProof
import Langlands.Representation.Aubert.General.TerminalLinear

/-! # A common rational comparison on the induction and its reflection -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Aubert.General.RationalPointFamily
universe u v w i g r o a l

namespace OrderedConnected
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false

private def changeGroup {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {J : B.Duality} {H H' : B.C.G}
    (D : FullAction (B.Y.group H) (J.dual H)) (e : H' = H)
    (A : SmoothRep.{0,g,max g r} ℂ (B.Y.group H').X) (m : A.HasFiniteLength) :
    (FullAction.along (J := J) D e).obj ⟨A,m⟩ ≅
      (D.D.obj ⟨SmoothRep.pullback (OrderedImages.along (B := B) e) A,
        SmoothRep.pullbackFunctor_preservesFiniteLength _ _ m⟩).obj := by
  subst H'
  exact Iso.refl _

section
variable {F G : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {E : RationalRealization F G} {W V : FinRep.{g,r} G}

private theorem target (C : Models E W V) (ho : RationalAubertOppositeInductionStatement.{g,r})
    (S : C.Extensions) : (C.coefficients ho S).target (C.total ho) = C.μ := by
  simp [OrdinaryInduction.Coefficients.target, Models.total, Models.coefficients,
    inducedDualTargetIso]

private theorem reflection (ordinary : OrdinaryInductionStatement.{g,max (g+1) r,g})
    (hi : RationalAubertFunctorInvolutivityStatement.{g,r})
    (ho : RationalAubertOppositeInductionStatement.{g,r}) (C : Models E W V)
    (R : W ⟶ W) (A : V ⟶ V) (reg : C.Regular ho R A)
    (bij : Function.Bijective (SmoothRep.hom R.hom)) :
    ∃ M : AubertModel.{g,max (g+1) r,g} V.obj.representation (SmoothRep.hom A.hom)
          W.obj.representation (SmoothRep.hom R.hom), M.Descent ∧ Nonempty M.Ordinary := by
  let _ := E.actionFaithful hi
  obtain ⟨hr, ha, S, hd⟩ := reg
  refine ordinary.2 E.aubertAction (C.P.realizedOppositeInductionAction C.e) W V
    (C.total ho) R A bij (C.coefficients ho S) ⟨hr, ha, ?_⟩
  rw [target]
  exact hd

private theorem reflectionMaps (ordinary : OrdinaryInductionStatement.{g,max (g+1) r,g})
    (hi : RationalAubertFunctorInvolutivityStatement.{g,r})
    (ho : RationalAubertOppositeInductionStatement.{g,r})
    {H : Type g} [Group H] [TopologicalSpace H] (e : G ≃ₜ* H)
    {U Z : Type (max (g+1) r)} [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
    {σ : Representation ℂ H U} {ρ : Representation ℂ G Z}
    (R : σ.IntertwiningMap σ) (A : ρ.IntertwiningMap ρ)
    (s : IsSmooth σ) (m : (SmoothRep.of _ s).HasFiniteLength)
    (t : IsSmooth ρ) (n : (SmoothRep.of _ t).HasFiniteLength)
    (C : Models.{g,r} E ⟨SmoothRep.pullback e (SmoothRep.of _ s),
        SmoothRep.pullbackFunctor_preservesFiniteLength e _ m⟩ ⟨SmoothRep.of _ t,n⟩)
    (reg : C.Regular ho (ObjectProperty.homMk (SmoothRep.ofHom (pullOperator e R)))
      (ObjectProperty.homMk (SmoothRep.ofHom A))) (bij : Function.Bijective R) :
    ∃ M : AubertModel.{g,max (g+1) r,g} ρ A (σ.comp e.toMonoidHom) (pullOperator e R),
      M.Descent ∧ (Nonempty M.Ordinary ∨ Nonempty M.Componentwise) := by
  obtain ⟨M,desc,piece⟩ := reflection ordinary hi ho C _ _ reg bij
  exact ⟨M,desc,.inl piece⟩
end

private def action {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {L : LocalGroup.{g}} (E : RationalRealization F L.X)
    (hc : ∀ x, x ∈ L.identity) (d : L.Irr.{g,max (g+1) r} → L.Irr.{g,max (g+1) r})
    (hd : (E.packetModels.{g,r} hc).dual = d) : FullAction L d where
  D := E.aubertAction.{g,r}
  models := by
    rw [← hd]
    exact (E.fullAction.{g,r} hc).models

private theorem bijective {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {T : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {q : B.Presentation x} {R : T.Operators}
    (norm : PacketCoordinates.Normalized R q) (j : q.Class) :
    Function.Bijective (R.selfMap q q.flipAll j) := by
  obtain ⟨unit,⟨Z,nat,comp⟩,ext⟩ := norm j
  exact PacketTable.Transfers.Operators.selfMap_bijective unit nat comp ext q.flipAll

end OrderedConnected
open OrderedConnected

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem orderedConnected : CoTempered.OrderedConnectedStatement.{u,v,w,i,g,r,o,a,l} := by
  intro ordinary hi ho W _ _ K B T I x X J p Y q R h e₀ F _ _ _ _ _ E hc dual labels norm cmp
  let a := B.unique ((B.group_eq X.swap.original).trans (B.group_eq x).symm)
  let e := OrderedImages.along (B := B) a
  let D := action.{g,r} E hc (J.dual (B.P x).group) dual
  refine ⟨e₀, labels, .inl ⟨D, ?_⟩, ?_⟩
  · intro d
    obtain ⟨s,m,t,n,C,_⟩ := cmp d
    refine ⟨s,m,⟨?_⟩⟩
    exact SmoothRep.equivOfIso (changeGroup.{u,v,w,i,g,max (g+1) r,o}
      (J := J) D a (SmoothRep.of _ s) m ≪≫
      (SmoothRep.finiteLengthProperty.{g,max (g+1) r} (B.group x).X).ι.mapIso (C.total ho))
  · intro one d
    let j := (B.packet q.residual).toSupport d
    obtain ⟨s,m,t,n,C,reg⟩ := cmp d
    have bij := bijective (norm one) j
    let c := (B.packet p.residual).toSupport (e₀ (residualEquiv X p Y q h d))
    exact ⟨e, reflectionMaps.{g,r} ordinary hi ho e (R.selfMap q q.flipAll j)
      (R.selfMap p p.flipAll c) s m t n C (reg one) bij⟩

end Langlands.Endoscopy.CoTempered
