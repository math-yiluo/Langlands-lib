import Langlands.Endoscopy.GlobalPacket.Exhaustion.GroupedTrace
import Langlands.Endoscopy.GlobalPacket.Exhaustion.SelectedLabels
import Langlands.Endoscopy.GlobalPacket.Exhaustion.ProjectedProducts
import Langlands.Endoscopy.GlobalPacket.Exhaustion.OmittedSites

/-! # Absent simple sites in the comparison on the remaining forms -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 14500000
set_option synthInstance.maxHeartbeats 250000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL Langlands.Endoscopy.Data
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.Spectral Langlands.Stabilization.Spectral.AdelicTwist.Stability

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Langlands.Stabilization.Spectral.Theorem
open Langlands.Stabilization
open Langlands.Global.AdelicGroupPoints Langlands.HarmonicAnalysis Langlands.TraceFormula
open Packet
open Filter HeckeBlockRadius

universe r u v w k i p b m y v' r' w' m' n' q'

/-- From the family identity on the remaining sites, selected inducing labels
and total identities on proper products, exclude all the absent simple fibres
and supply the three support hypotheses of `GroupedAtSites`. -/
def RemainingSitesStatement : Prop :=
  SelectedLabelsStatement.{k,v',r',w',m',n',q'} → ResidualTransportStatement.{k,v',r',w',m',n',q'} →
  ProjectedProductsStatement.{k} → OmittedSitesStatement.{k,i,p,b,m,y} →
  AbsentComponentsStatement.{k,0,0,0,0,0,0,0,0} → StableFactorsStatement.{k} →
  ProductRangeStatement.{k} → BlockCancellationStatement →
  LowerInductionStatement.{k} → ResidualSupportStatement.{k} →
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} (U : P.ComparisonData N d)
    {E : Type} [Field E] [NumberField E] [Algebra F E] [CompactSpace (AdeleQuotient E)] {C : CuspidalData.{k}} {n : ℕ}
    {Φ : HeckeParameter X E C n} {O : AutomorphicModel X.D}
    (Y : P.SpectralExpansion Φ N d O) {Z : P.SimpleSites} {R : HeckeRanks F E C}
    (Q : Z.Spectra Φ R) (A₀ : U.Comparison), U.AtParameters A₀ Y →
    letI := Z.affine
    letI := Z.finiteType
    let J := Z.family Φ U.ordinary Y.W'
    let J' := Q.family U.ordinary Y.W'
    R.Below n → J.Frames →
    (∀ᶠ v in cofinite, ∀ hv : v ∉ X.U.bad, Nonempty (HeckeDualBlocks.Chart Φ hv)) →
    Opposite Φ →
    ∀ (c : Z.simple → E ≃+* E) (T' : ∀ j, Target F n E (c j)) (src : ∀ j, Source (T' j) C),
    let omitted := fun ψ => {e : B.J | ∃ h : e ∈ Z.simple, (src ⟨e, h⟩).Absent ψ}
    (∀ ψ, RemainingForms J ψ (omitted ψ) (Y.W (Φ.t ψ))) →
    (∀ ψ, SiteLocalizations.{k,i,p,b,m,y} J ψ (omitted ψ)) →
    (∀ j, let G := J'.stage j
          ∀ V (h : G.X.V ⊆ V), SelectedLabels.{k,v',r',w',m',n',q'} (src j) G R
            (Q.model j).H (_regular := (Q.model j).M.classes) (G.D.level V h)) →
    (∀ j ψ, (src j).Absent ψ →
      let B₀ := D.proper (P.site j.val)
      let G := J'.stage j
      let W := Q.proper U.ordinary Y.expansions (Φ.t ψ) (Φ.t_nonneg ψ) j
      ∀ e, ProjectedProducts (src j) Φ R (Φ.t ψ) (Y := B₀.Y e) (X := G.X)
        ((Q.products j (Φ.t ψ) (Φ.t_nonneg ψ)).σ e) (B₀.M e).T G.T (W.L' e) (W.U' e)) →
    (∀ j ψ, (src j).Absent ψ → (J.stage j).selected ψ = ∅ ∧
      J.traceForm ψ (Y.traceable Q U.ordinary (Φ.t ψ) (Φ.c ψ)) j = 0) ∧
    (∀ j ψ, (src j).Absent ψ → SiteProbes U Y Q A₀ ψ j) ∧
    (∀ j ψ, (src j).Absent ψ →
      let B₀ := D.proper (P.site j.val)
      ∀ e, StableFactors (src j) Φ R (Φ.t ψ) (Y := B₀.Y e)
        ((Q.products j (Φ.t ψ) (Φ.t_nonneg ψ)).σ e)
        ((J'.stage j).T.transfer.val ∘ (B₀.M e).T.transfer.val)
        ((Q.proper U.ordinary Y.expansions (Φ.t ψ) (Φ.t_nonneg ψ) j).C' e)) ∧
    (∀ j, let G := J'.stage j
          ∀ V (h : G.X.V ⊆ V), LowerInducing (src j) G R (Q.model j).H
            (_regular := (Q.model j).M.classes) (G.D.level V h))

end Langlands.Endoscopy.GlobalPacket.Exhaustion
