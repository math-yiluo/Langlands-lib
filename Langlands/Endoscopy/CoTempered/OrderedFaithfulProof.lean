import Langlands.Endoscopy.CoTempered.OrderedFaithful
import Langlands.Endoscopy.CoTempered.RationalAubertActionExact
import Langlands.Endoscopy.CoTempered.ArthurPacketOperatorsProof
import Langlands.Endoscopy.Classification.SignedActionApplicationProof

/-! # Faithfulness in the connected reflection and its packet applications -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
universe u t v w k i g r o a l f b d s z

namespace OrderedFaithful
open Langlands.Endoscopy.Classification Aubert.General.RationalPointFamily OrderedConnected

section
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

/-- The target recovered from the total comparison is the one used in the deformation. -/
private theorem target (C : Models E W V) (ho : RationalAubertOppositeInductionStatement.{g,r})
    (S : C.Extensions) : (C.coefficients ho S).target (C.total ho) = C.μ := by
  simp [OrdinaryInduction.Coefficients.target, Models.total, Models.coefficients,
    inducedDualTargetIso]

private theorem reflection (ordinary : OrdinaryInductionStatement.{g,max (g+1) r,g})
    (ho : RationalAubertOppositeInductionStatement.{g,r}) (C : Models E W V)
    (R : W ⟶ W) (A : V ⟶ V) (reg : C.Regular ho R A)
    (bij : Function.Bijective (SmoothRep.hom R.hom)) :
    ∃ M : AubertModel.{g,max (g+1) r,g} V.obj.representation (SmoothRep.hom A.hom)
          W.obj.representation (SmoothRep.hom R.hom), M.Descent ∧ Nonempty M.Ordinary := by
  let _ := E.aubertAction_faithful.{g,r}
  obtain ⟨hr, ha, S, hd⟩ := reg
  refine ordinary.2 E.aubertAction (C.P.realizedOppositeInductionAction C.e) W V
    (C.total ho) R A bij (C.coefficients ho S) ⟨hr, ha, ?_⟩
  rw [target]
  exact hd

private theorem reflectionMaps (ordinary : OrdinaryInductionStatement.{g,max (g+1) r,g})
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
  obtain ⟨M,desc,piece⟩ := reflection ordinary ho C _ _ reg bij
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

set_option maxHeartbeats 4000000 in
/-- Match the whole inductions and, for one block, descend the two reflection operators. -/
theorem connected : Connected.{u,v,w,i,g,r,o,a,l} := by
  intro ordinary W _ _ K B T I x X J p Y q R h e₀ F _ _ _ _ _ E hc dual labels norm cmp
  let ho := rationalAubertOppositeInduction.{g,r}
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
    exact ⟨e, reflectionMaps.{g,r} ordinary ho e (R.selfMap q q.flipAll j)
      (R.selfMap p p.flipAll c) s m t n C (reg one) bij⟩

end

open Langlands.Endoscopy.Classification PacketCoordinates PacketTable.Transfers
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open LocalGroup.OrderedOrbits Aubert.General.RationalPointFamily OrderedSwap
open scoped Classical

section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}

set_option maxHeartbeats 2000000 in
/-- Combine the unpaired operator laws with multiplicativity of the signed extensions. -/
private theorem normalize {B : PacketTable.{t,v,k,i,g,r,o} K}
    {T : B.Transfers.{t,v,k,i,g,r,o,a}} {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    {A : StarCommonField.{g,g,r,i,o,t,v,k,l} B S} {R : T.Operators}
    {x : Key K} {p : B.Presentation x}
    (he : T.ECR2 p.residual) (hm : (B.packet p.residual).MultiplicityFree)
    (H : ArthurPresentation.{g,t,v,k,i,g,r,o,a,l,f,b} A R p) : Normalized R p := by
  obtain ⟨⟨na, unpaired⟩, θ, T₀, F, ht, hl, hp⟩ := H
  obtain ⟨U, hu⟩ := R.linear.exists_twists p θ T₀
  have lifts : R.SignedLifts p U := by
    intro w m
    unfold PacketTable.GeneralLinear.Twists.conjugate
    rw [hu.1]
    exact hl w m
  have inv : ∀ j, Function.Involutive (U.θ (p.gl j)) := by rw [hu.1]; exact ht
  intro c
  obtain ⟨Z, J, _⟩ := unpaired c
  obtain ⟨unit, natural, comp⟩ := arthurPacketRealized Z J
  obtain ⟨k, hk⟩ := c.property
  have eq : (B.packet p.residual).toSupport k = c := Subtype.ext hk
  have act := Operators.leviSignedTrace R p U F lifts inv he (hp U hu) c k eq
    (fun j hj => congrArg _ (hm (congrArg Subtype.val (hj.trans eq.symm))))
  exact ⟨unit, ⟨Operators.GenericRealization.translates Z, natural, comp⟩, act.2.2.2⟩

private theorem tempered (L : LocalSystem.{t,v,k,i,g,r,o,a} V)
    (G : Index (Quadratic V)) (ht : L.ComponentTemperedInput G)
    (x : Key K) (hx : x.G.degree ≤ G.degree) (temp : x.G.Tempered x.ψ) :
    (L.transfer K).ECR2 x ∧ ((L.table K).packet x).MultiplicityFree := by
  obtain ⟨H, e, ψ⟩ := x
  subst K
  have h := ht H hx ψ temp
  exact ⟨h.1.2.2, fun _ _ e => h.2.2.1.1 (Subtype.ext e)⟩

private theorem compatible (L : LocalSystem.{t,v,k,i,g,r,o,a} V)
    (G : Index (Quadratic V)) (hp : L.PacketInput G)
    (x : Key K) (hx : x.G = G ∨ x.G.degree < G.degree) (temp : x.G.Tempered x.ψ) :
    (L.ops K).Compatible x := by
  obtain ⟨H, e, ψ⟩ := x
  subst K
  change H = G ∨ H.degree < G.degree at hx
  rcases hx with rfl | lt
  · exact (hp.1 _ temp).2.1
  · exact (hp.2 H lt _).2.1

variable (D : Lemmas.{t,v,k,i,g,r,o,a,l,f,b,d,s,z})
    (L : LocalSystem.{t,v,k,i,g,max (g+1) r,o,a} V) (G : Index (Quadratic V))
    {Λ : Type l} {S : StandardModules.{g,max (g+1) r,l} Λ}
    (A : StarCommonField.{g,g,max (g+1) r,i,o,t,v,k,l} (L.table G.extension) S)
    (I : Reflections.{t,v,k,i,g,max (g+1) r,o} (L.table G.extension))

set_option maxHeartbeats 4000000 in
include D I in
private theorem original (hp : L.PacketInput G) (ht : L.ComponentTemperedInput G)
    (hb : (L.table G.extension).TrivialEndpoint)
    (even : ∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.Tempered x.ψ →
      (L.table G.extension).EvenAction x)
    {x : Key G.extension} (hx : x.G.degree ≤ G.degree) (q : (L.table G.extension).Presentation x)
    (temp : q.residual.G.Tempered q.residual.ψ)
    (J : OrderedLifts.Realization.{g,t,v,k,i,g,max (g+1) r,o,a,l,f,b,d,z}
      A (L.ops G.extension) q) : Normalized (L.ops G.extension) q := by
  obtain ⟨N, _⟩ := D.lifts.2 D.orbital D.transfer D.matching L G hp hx A (L.ops _) q J
  obtain ⟨T⟩ := D.normalization.2 D.orbital D.matching hb A (L.ops _) q N I
  have hq := (residualBound q).trans hx
  obtain ⟨he, hm⟩ := tempered L G ht q.residual hq temp
  have row : OrderedLevi.Row.{t,v,k,i,g,max (g+1) r,o,s,g} (L.table G.extension) q.residual
      (shift.{t,v,k,i,g,max (g+1) r,o} I q.residual) := by
    refine ⟨fun h s => dite_eq_right h, Or.inl ⟨temp, hm, ?_⟩⟩
    intro ho
    obtain ⟨_, w, _, _, act⟩ := even q.residual hq temp ho.1
    exact ⟨I _ ho, w, act, fun s => dite_eq_left ho⟩
  have H := D.levi D.image D.lifting A (L.ops _) q hb he T.unpaired
    ⟨T.θ, T.T, T.F, T.involution, T.lift, _, row, T.Y, T.geometry, T.orbit⟩
  exact normalize he hm H.1

set_option maxHeartbeats 5000000 in
/-- Compare on the assigned residual labels and the given packet duality. -/
theorem analysis : Analysis.{t,v,k,i,g,r,o,a,l,f,b,d,s,z} := by
  intro D V _ _ L G hp ht hb even Λ S A U ha M I H
  refine ⟨H.duality, H.cuts, ?_, H.operators, ?_⟩
  · intro x h co h'
    obtain ⟨hr, terms⟩ := H.terminal x h co h'
    exact D.terminal.2 (U.source x h co).swap hr (I x h') (M _) terms
  intro x hx p co X Y q hsize h blocks
  obtain ⟨cmp, lifts⟩ := H.pairs x hx p co q hsize h blocks
  refine ⟨?_, lifts⟩
  obtain ⟨e₀, he⟩ : ∃ e₀, AssignedBy Y U.J e₀ :=
    ha p.residual ((residualBound p).trans hx.bound) co
  have dual : (M ((L.table G.extension).P x).group).dual =
      U.J.dual ((L.table G.extension).P x).group := by rw [H.duality]; rfl
  rcases cmp e₀ he with ⟨h', views⟩ | conn
  · have hc := compatible L G hp X.swap.original hx.1 X.swap.tempered
    exact (D.descent.2 D.images X U.J p Y q (L.ops _) h e₀ (I x h') (M _) dual hc
      he.1 views).2
  · let H₀ := A.P.F.canonicalTopologicalData
    let := H₀.topology
    let := H₀.valuativeRel
    let := H₀.localField
    obtain ⟨na, E, hc, hd, views⟩ := conn
    refine connected.{t,v,k,i,g,r,o,a,s} D.ordinary X U.J p Y q (L.ops _) h e₀
      E hc (hd.trans dual) he.1 ?_ views
    intro one
    obtain ⟨J⟩ := lifts one
    have temp : q.residual.G.Tempered q.residual.ψ := by rw [h]; exact Y.swap.tempered
    exact original D L G A I hp ht hb even (x := X.swap.original)
      hx.bound q temp J

end

section
open MeasureTheory OrderedBounded
variable {V : Type t} [Group V] [TopologicalSpace V]
    {Λ : Type l} {S : StandardModules.{g,max (g+1) r,l} Λ}
    {L : LocalSystem.{t,v,k,i,g,max (g+1) r,o,a} V} {G : Index (Quadratic V)}
    {U : PacketTable.AubertFamily.{t,v,k,i,g,max (g+1) r,o,s} (L.table G.extension) G.degree}
    {A : StarCommonField.{g,g,max (g+1) r,i,o,t,v,k,l} (L.table G.extension) S}
    {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {T : (L.table G.extension).Operators.{t,v,k,i,g,r,o,g} F}
    {I : Reflections.{t,v,k,i,g,max (g+1) r,o} (L.table G.extension)}
    {ho : RationalAubertOppositeInductionStatement.{g,r}}
    (H : Data.{t,v,k,i,g,r,o,a,l,f,b,d,s,z} L G U A T I ho)

set_option maxHeartbeats 3600000 in
include H in
/-- The whole presentation has no blocks, so the outer case supplies the terminal terms. -/
private theorem terminal (ha : U.Assigned) (x : Key G.extension)
    (hx : x.G.degree ≤ G.degree) (c : x.G.CoTempered x.ψ)
    (out : Outer.{t,v,k,i,g,max (g+1) r,o} (L.table G.extension) x) :
    ((L.table G.extension).group x).haar.Regular ∧
    OrderedTerminal.Terms.{t,v,k,i,g,max (g+1) r,o,g} (U.source x hx c).swap
      (I x out) (T.models ((L.table G.extension).P x).group) := by
  let B := L.table G.extension
  let X := U.source x hx c
  let p := PacketTable.Presentation.whole B x
  let q := PacketTable.Presentation.whole B X.swap.original
  have need : Needed.{t,v,k,i,g,r,o} G p := Or.inr ⟨out, rfl⟩
  constructor
  · obtain ⟨J⟩ := H.operators x hx c p need
    let : SecondCountableTopology (B.group x).X := J.Q.countRes
    exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨e, he⟩ : ∃ e, AssignedBy X U.J e := ha x hx c
  have cmp := (H.pairs x hx c p need c q rfl rfl (fun j => Fin.elim0 j)).1 e he
  rcases cmp with ⟨_, ι, lc, na, ft, lo, C, Z, μ, haar, terms, _⟩ | conn
  · exact ⟨lc, na, ι, ft, lo, C, Z, μ, haar, terms⟩
  · obtain ⟨_, _, all, _⟩ := conn
    exact ((I x out).not_mem (all _)).elim

set_option maxHeartbeats 3400000 in
private theorem analysisData [CharZero F] (D : BoundedLemmas.{t,v,k,i,g,r,o,a,l,f,b,d,s,z})
    (ha : U.Assigned) (H : Data.{t,v,k,i,g,r,o,a,l,f,b,d,s,z} L G U A T I rationalAubertOppositeInduction) :
    OrderedAnalysis.Data.{t,v,k,i,g,r,o,a,l,f,b,d,s,z} L G U A T.models I rationalAubertOppositeInduction := by
  refine ⟨H.duality, ?_, terminal H ha, ?_, ?_⟩
  · intro x hx c s
    obtain ⟨Y, geo, common⟩ := H.cuts x hx c s
    exact ⟨Y, D.cuts.2 D.criteria D.signs D.connected D.localData.orbital D.localData.matching
      D.matching D.chart T Y (U.source x hx c).swap (L.presents _) H.catalog geo common⟩
  · exact fun x hx p => H.operators x hx.bound hx.2 p (Or.inl hx)
  · exact fun x hx p => H.pairs x hx.bound hx.2 p (Or.inl hx)

set_option maxHeartbeats 5200000 in
/-- Transport the inputs to the degree cap and apply the ordered comparison
with the packet models over the fixed ground field. -/
theorem bounded : Bounded.{t,v,k,i,g,r,o,a,l,f,b,d,s,z} := by
  intro D V _ _ L G hp ht pair endpoint even Λ S A U rows tw choices R F U' H T I data
  let := H.topology
  let := H.valuativeRel
  let := H.localField
  let : CharZero A.P.F.Carrier := Algebra.charZero_of_charZero (Padic A.P.p) A.P.F.Carrier
  have ha : U'.Assigned := (D.family U).1.mpr rows.assigned
  obtain ⟨packet, temp⟩ := D.cut L G G.degree le_rfl
  refine D.comparison D.cut D.exchange D.fibers D.localData.lifts D.localData.orbital
    D.localData.transfer D.localData.matching L G hp ht pair even A U rows tw choices T.models I ?_
  refine analysis D.localData R G (packet hp) (temp ht) endpoint ?_ F U' ha T.models I
    (analysisData D ha data)
  intro x hx h
  exact (D.fibers.2 L G ht pair G.extension x hx h (even x hx h)).1

end

/-- Drop the additional inputs of the connected formulation. -/
theorem Connected.compat (h : Connected.{t,v,k,i,g,r,o,a,s}) :
    CoTempered.OrderedConnectedStatement.{t,v,k,i,g,r,o,a,s} := by
  intro ordinary _ _
  exact h ordinary

theorem Lemmas.ofFull (D : OrderedAnalysis.Lemmas.{t,v,k,i,g,r,o,a,l,f,b,d,s,z}) :
    Lemmas.{t,v,k,i,g,r,o,a,l,f,b,d,s,z} :=
  ⟨D.lifts, D.orbital, D.transfer, D.matching, D.normalization, D.image, D.lifting,
    D.levi, D.terminal, D.images, D.descent, D.ordinary⟩

/-- The strengthened analysis specializes to the original interface. -/
theorem Analysis.compat (h : Analysis.{t,v,k,i,g,r,o,a,l,f,b,d,s,z}) :
    OrderedAnalysisStatement.{t,v,k,i,g,r,o,a,l,f,b,d,s,z} := by
  intro D
  exact h (Lemmas.ofFull D)

/-- The strengthened bounded result specializes to the original interface. -/
theorem Bounded.compat (h : Bounded.{t,v,k,i,g,r,o,a,l,f,b,d,s,z}) :
    OrderedBoundedStatement.{t,v,k,i,g,r,o,a,l,f,b,d,s,z} := by
  intro D
  exact h ⟨Lemmas.ofFull D.localData, D.criteria, D.signs, D.connected, D.matching, D.chart,
    D.cuts, D.cut, D.family, D.exchange, D.fibers, D.comparison⟩

end OrderedFaithful

/-- The three ordered comparisons using faithfulness of the rational Aubert action. -/
theorem orderedFaithful : OrderedFaithfulStatement.{t,v,k,i,g,r,o,a,l,f,b,d,s,z} :=
  ⟨OrderedFaithful.connected, OrderedFaithful.analysis, OrderedFaithful.bounded⟩

end Langlands.Endoscopy.CoTempered
