import Langlands.Endoscopy.CoTempered.MixedMatrixRays

/-! # Independence of the terminal sign for charted GL rows -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open ECR MixedReplacement PacketTable MixedComparisonKeys PrincipalCuts MeasureTheory
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open SimultaneousTransfer HarmonicAnalysis TraceFormula
open Langlands.Endoscopy.Classification.PrincipalCuts.Rational
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances _root_.CategoryTheory.MonObj
open scoped Classical
universe u uc l t v k i g r o a m w ul n
namespace MixedKeyRows
set_option maxHeartbeats 5000000

/-- For fixed charted keys, the signed terminal comparison is independent of
the two GL models and of the detecting map and degree. -/
def ChartedSignStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1}
    (hc : letI := (fieldData F E).topology; Continuous σ) {ψW : AdditiveCharacter F E}
    {c : Correspondence.FullMap.{u,uc,max u l} (E.asPadicField (p := p))}
    {nn : ℕ} {d : Fin nn → ℕ} {X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}
    {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {a b : Key K} {hg : (B.P a).group = (B.P b).group}
    {L₀ : Type m} [Field L₀] [ValuativeRel L₀] [TopologicalSpace L₀]
    [IsNonarchimedeanLocalField L₀] [CharZero L₀]
    {G₀ T₀ : GroupScheme (Spec (CommRingCat.of L₀))}
    [IsAffine G₀.X.left] [LocallyOfFiniteType G₀.X.hom] [IsAffineHom G₀.X.hom]
    [IsAffine T₀.X.left] [LocallyOfFiniteType T₀.X.hom] [IsAffineHom T₀.X.hom]
    {α : G₀ ≅ G₀} {Q : Source α} {E₀ : Auxiliary (Iso.refl T₀) (Iso.refl T₀)}
    {S : Stable E₀} {N : NormData α (Iso.refl T₀)} {M : MatchingData N Q S}
    [SecondCountableTopology (D.gl a).glGroup.X]
    [SecondCountableTopology (connected (B.group a)).X]
    [SecondCountableTopology (D.gl b).glGroup.X]
    [SecondCountableTopology (connected (B.group b)).X]
    (_Kc : ChartedKeys σ hσ ψW c D X a b hg M) (P P' : RowPair σ hσ hc ψW c X D a b),
    P.β = P'.β

end MixedKeyRows

namespace MixedImageFamily
open TwistedAubert MixedSourceLevis MixedKeyRows
open MixedPrincipalImage MixedAmbientFamily MixedComparisonKeys MixedAllSource
universe j
set_option maxHeartbeats 5000000

/-- When row pairs exist, it suffices to construct matrix rays for the
transport selected at one pair. This also applies to unmarked keys. -/
theorem AtKeys.ofMatrixRepresentative (unique : ChartedSignStatement.{u,uc,ul,t,v,k,i,u,max (u+1) r,o,a,u})
    (rays : MixedMatrixRaysStatement.{t,v,k,i,u,max (u+1) r,o,a,u,ul})
    (hK : ChartedKeyChangeStatement.{u,uc,ul,t,v,k,i,u,max (u+1) r,o,a,u})
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (R : MixedOperators.RowContext.{u,uc,ul} F E)
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,u,max (u+1) r,o} K} (D : B.Transfers.{t,v,k,i,u,max (u+1) r,o,a})
    {L₀ : Type u} [Field L₀] [ValuativeRel L₀] [TopologicalSpace L₀]
    [IsNonarchimedeanLocalField L₀] [CharZero L₀]
    (T : B.GeometricOperators.{t,v,k,i,u,r,o,u} L₀) (marked : Prop)
    {nn : ℕ} {d : Fin nn → ℕ} (Z : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j))
    (a b : Key K)
    {hg : (B.P a).group = (B.P b).group}
    {G₀ T₀ : GroupScheme (Spec (CommRingCat.of L₀))}
    [IsAffine G₀.X.left] [LocallyOfFiniteType G₀.X.hom] [IsAffineHom G₀.X.hom]
    [IsAffine T₀.X.left] [LocallyOfFiniteType T₀.X.hom] [IsAffineHom T₀.X.hom]
    {α : G₀ ≅ G₀} {Q : Source α} {E₀ : Auxiliary (Iso.refl T₀) (Iso.refl T₀)}
    {S : Stable E₀} {N : NormData α (Iso.refl T₀)} {M : MatchingData N Q S}
    [SecondCountableTopology (D.gl a).glGroup.X]
    [SecondCountableTopology (connected (B.group a)).X]
    [SecondCountableTopology (D.gl b).glGroup.X]
    [SecondCountableTopology (connected (B.group b)).X]
    (C : ChartedKeys R.σ R.square R.ψ R.c D Z a b hg M)
    (O : D.OrderedCuts a 0) (e : O.rows.Relabel (D.packetRows a 0))
    [(B.group a).haar.Regular] (A : (B.group a).ComponentChoice)
    (τ : Equiv.Perm (N.rows E₀)) (c : rationalPoints T₀ ≃ₜ* rationalPoints T₀)
    (coh : S.Coherent) (cen : S.CentralMeasures) (tor : S.TorusMeasures)
    {Y : Type u} [TopologicalSpace Y] [ZeroDimensionalSpace Y]
    (params : (MixedSourceMatching.localData M coh cen tor).Parameters Y)
    (ht : IsConnectedReductive T₀) (labels : OperatorLabels T O e)
    (geom : Nonempty (RowPair.{u,uc,ul} R.σ R.square R.continuous R.ψ R.c Z D a b) →
      ∃ P : RowPair.{u,uc,ul} R.σ R.square R.continuous R.ψ R.c Z D a b,
      let X := (hK R.continuous C P).choose
      ∃ cut : ∀ s, reflect s = s → CutLevi (X.Y.atSource X.groupIndex) s,
        MatrixRays (Z := O) (e := e) M C.C C.J cut)
    (sym : Symmetry M τ c) (align : ∀ z, C.J.e (c z) = act A (C.J.e z))
    (rev : MixedSourceMatching.Reverse.{u,j,u} params τ) (fwd : marked → params.Covered.{u,j,u})
    (hinv : marked → Function.Involutive (rationalPoints.mapEquiv α)) :
    AtKeys.{u,r,i,o,t,v,k,a,uc,ul,j} hK R D T marked Z a b := by
  refine .ofMatrix rays hK R D T marked Z a b C O e A τ c coh cen tor params ht labels ?_
    sym align rev fwd hinv
  intro P
  obtain ⟨P', h⟩ := geom ⟨P⟩
  let property (β : ℂ) (w : ∃ X : KeyChange.{u,max (u+1) r,i,o,t,v,k,a,u,ul} D (fieldData F E) a b β,
      ∀ f, X.twisted f = C.twisted β f) : Prop :=
    let X := w.choose
    ∃ cut : ∀ s, reflect s = s → CutLevi (X.Y.atSource X.groupIndex) s,
      MatrixRays (Z := O) (e := e) M C.C C.J cut
  have transport (β z : ℂ) (eq : β = z) : ∀ hβ hz, property β hβ → property z hz := by
    intro hβ hz
    subst z
    exact id
  exact transport _ _ (unique R.continuous C P' P) (hK R.continuous C P') (hK R.continuous C P) h

end MixedImageFamily
end Langlands.Endoscopy.CoTempered
