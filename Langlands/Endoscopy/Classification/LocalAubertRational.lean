import Langlands.Endoscopy.Classification.AubertPrincipalGeometry
import Langlands.Endoscopy.Classification.LocalAubertCharts

/-! # Recovering the principal rational model from the matching charts -/

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification
open PrincipalCuts PrincipalCuts.Rational SimultaneousTransfer Langlands.GroupScheme TwistedAubert
open scoped Classical PointInstances
universe u v w i g r o a b d k t

variable {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {α : G ≅ G} {Q : Source α}

/-- Keep the original centralizers, orbit measures and component formulas
when the prescribed Haar measure is the one used by the source. -/
theorem PrincipalCuts.InvolutiveGroup.hasSource (h : InvolutiveGroup α)
    (hω : Q.ω = 1) {dg₀ : Measure (rationalPoints G)} [dg₀.IsHaarMeasure] (he : dg₀ = Q.dg) :
    ∃ m : OrbitalMeasures α dg₀, h.source m = Q := by
  subst dg₀
  cases Q with
  | mk red fin ω cont dg model le neutral full components =>
    change ω = 1 at hω
    subst ω
    exact ⟨⟨model,neutral,full,components⟩,rfl⟩

private theorem chart_ext {L : LocalGroup.{g}} {R : LocalGroup.{r}}
    {θ : MulAut L.X} {τ : MulAut R.X} {C J : OrbitChart L R θ τ}
    (e : ∀ z, C.e z = J.e z) : C = J := by
  have he := ContinuousMulEquiv.ext e
  cases C
  cases J
  cases he
  rfl

namespace PacketTable.GLComparison
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D s H)
    (C : OrbitChart (Rational.group Q.dg) (D.gl x).glGroup
      (rationalPoints.mapEquiv α) (D.gl x).twist)
    (ht : Function.Involutive (D.gl x).twist)

/-- Pull a rational chart through the target matrix coordinates. -/
def schemeOfChart : Y.SchemeModel α where
  group := ⟨Q.reductive, fun z => C.e.injective (by rw [C.twist, C.twist, ht])⟩
  matrix := letI := H.topology; C.e.trans Y.target.symm
  twist z := by
    let := H.topology
    apply Y.target.injective
    simp only [ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.apply_symm_apply,
      Y.newTwist, C.twist]

theorem schemeOfChart_target (z : rationalPoints G) :
    (Y.schemeOfChart C ht).target z = C.e z := by
  let := H.topology
  exact Y.target.apply_symm_apply (C.e z)

theorem schemeOfChart_dg : (Y.schemeOfChart C ht).dg = Q.dg := by
  let A := Y.schemeOfChart C ht
  have he : A.target = C.e := ContinuousMulEquiv.ext (Y.schemeOfChart_target C ht)
  change (D.gl x).glGroup.haar.map A.target.symm = Q.dg
  rw [he, ← C.haar, Measure.map_map (show Measurable C.e.symm from C.e.symm.continuous.measurable)
    (show Measurable C.e from C.e.continuous.measurable)]
  have eq : C.e.symm ∘ C.e = id := funext C.e.symm_apply_apply
  rw [eq, Measure.map_id]

variable [CharZero F] [IsAffineHom G.X.hom]
    {T : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] [IsAffineHom T.X.hom]
    {L : Auxiliary (Iso.refl T) (Iso.refl T)} {S : Stable L} {N : NormData α (Iso.refl T)}
    (M : MatchingData N Q S)
    (J : OrbitChart (Rational.group S.dg) (connected (B.group x)) 1 1)
    (C₀ : OrbitChart (Rational.group Q.dg) (D.gl s.original).glGroup
      (rationalPoints.mapEquiv α) (D.gl s.original).twist)
    (J₀ : OrbitChart (Rational.group S.dg) (connected (B.group s.original)) 1 1)
    [SecondCountableTopology (D.gl x).glGroup.X]
    [SecondCountableTopology (connected (B.group x)).X]
    (same : Y.transport.SameHaar)
    (ha : ∀ z, Y.transport.changeGL (C.e z) = C₀.e z)
    (hb : ∀ z, connectedMap (B := B) s.packetGroup_eq.symm (J.e z) = J₀.e z)
    (hm : D.UsesMatchingData x M C J) (hm₀ : D.UsesMatchingData s.original M C₀ J₀)
    (Z : D.OrderedCuts x 0) (e : Z.rows.Relabel (D.packetRows x 0))
    (cut : ∀ s, reflect s = s → Y.CutLevi s)
    (hlevi : ∀ q ∈ standard x.G, (Z.ordinaryChart e q).levi.ReductivePoints F)
    (rays : let R := MatchingData.ofFactors M.factors M.compatible M.trivial M.ordinary
            (Y.sharedRowsOver F Z e cut (D.rationalRows x R C J)).data.RationalRays R C J)

include same ha hb hm hm₀ hlevi rays in
set_option maxHeartbeats 1400000 in
private theorem geometry_of_source (A : Y.SchemeModel α) (m : OrbitalMeasures α A.dg)
    (eq : A.source m = Q) (hC : ∀ z, A.target z = C.e z) :
    Y.PrincipalGeometry F Z e := by
  subst Q
  let V := A.coordinates m same
  have eqC : V.target = C := chart_ext hC
  have eqC₀ : V.source = C₀ := chart_ext fun z =>
    (V.change z).symm.trans ((congrArg Y.transport.changeGL (hC z)).trans (ha z))
  have eqJ₀ : sourceConnected J s = J₀ := chart_ext hb
  refine .ofFactors A m same J M.factors M.compatible M.ordinary
    L.upstairs.isConnectedReductive cut hlevi ?_
  dsimp only
  rw [eqC,eqC₀,eqJ₀]
  refine ⟨?_,?_,rays⟩
  · intro f t
    exact (hm f t).trans (M.matches_iff _ _ _)
  · intro f t
    exact (hm₀ f t).trans (M.matches_iff _ _ _)

include ht same ha hb hm hm₀ hlevi rays in
/-- Recover the principal model from charts already realizing the two matching
predicates. The chambers use the transversals selected from the given factors. -/
theorem geometry_of_rational_charts : Y.PrincipalGeometry F Z e := by
  let A := Y.schemeOfChart C ht
  obtain ⟨m,he⟩ := A.group.hasSource M.trivial (Y.schemeOfChart_dg C ht)
  exact Y.geometry_of_source C M J C₀ J₀ same ha hb hm hm₀ Z e cut hlevi rays
    A m he (Y.schemeOfChart_target C ht)

end PacketTable.GLComparison

namespace PacketTable
open CoTempered Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne

variable [CharZero F] [IsAffineHom G.X.hom]
    {T : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] [IsAffineHom T.X.hom]
    {L : Auxiliary (Iso.refl T) (Iso.refl T)} {S : Stable L} {N : NormData α (Iso.refl T)}
    {M : MatchingData N Q S}
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : B.Swap x} {p : ℕ} [Fact p.Prime] {F₀ : PadicField.{b} p}
    {E : Extension F₀} (ctx : MixedOperators.RowContext.{b,t,d} F₀ E)
    {n : ℕ} {m : Fin n → ℕ} {A : ∀ j, ARep nonarchimedean (weilSubgroup F₀ E) (m j)}
    [SecondCountableTopology (D.gl s.original).glGroup.X]
    [SecondCountableTopology (connected (B.group s.original)).X]
    [SecondCountableTopology (D.gl x).glGroup.X]
    [SecondCountableTopology (connected (B.group x)).X]
    (charts : MixedKeyRows.ChartedKeys ctx.σ ctx.square ctx.ψ ctx.c D A
      s.original x s.packetGroup_eq M)

private theorem connected_back {a a' : B.C.G} (e : a = a')
    (z : (connected (B.Y.group a)).X) :
    connectedMap (B := B) e.symm (connectedMap (B := B) e z) = z := by
  cases e
  rfl

set_option maxHeartbeats 1800000 in
/-- On the charts of a positive common-parity family, the target Arthur row
transports the involution. The change of charts identifies the original key. -/
theorem MeasuredComparison.geometry_of_charted {β : ℂ}
    (X : MeasuredComparison.{u,v,w,i,g,r,o,a,b,d} D s (fieldData F₀ E) charts.change β)
    {δ : ℂ} (hp : ∀ j, ctx.Parity (A j) δ) (pos : 0 < ∑ j, m j)
    (Z : D.OrderedCuts x 0) (e : Z.rows.Relabel (D.packetRows x 0))
    (cut : ∀ r, reflect r = r → X.Y.CutLevi r)
    (hlevi : ∀ q ∈ standard x.G, (Z.ordinaryChart e q).levi.ReductivePoints F)
    (rays : let R := MatchingData.ofFactors M.factors M.compatible M.trivial M.ordinary
            (X.Y.sharedRowsOver F Z e cut (D.rationalRows x R charts.C' charts.J')).data.RationalRays
              R charts.C' charts.J') : X.Y.PrincipalGeometry F Z e := by
  obtain ⟨tgt⟩ := ctx.existsRow arthurRow (X := fun j => swapRep (A j))
    (ε := δ) (fun j => MixedOperators.swap_parity ctx.lift (A j) (hp j)) pos
  obtain ⟨J,_⟩ := charts.tgt tgt
  have ht : Function.Involutive (D.gl x).twist := by
    let := (fieldData F₀ E).topology
    intro z
    obtain ⟨g,rfl⟩ := J.group.surjective z
    rw [← J.twist, ← J.twist]
    exact congrArg J.group (glTwist_involutive ctx.σ _ ctx.square g)
  refine X.Y.geometry_of_rational_charts charts.C' ht M charts.J' charts.C charts.J
    X.haar ?_ ?_ charts.uses' charts.uses Z e cut hlevi rays
  · intro z
    rw [X.change]
    exact congrArg charts.C.e (charts.C'.e.symm_apply_apply z)
  · intro z
    rw [← charts.connects z]
    exact connected_back (B := B) _ _

end PacketTable
end Langlands.Endoscopy.Classification
