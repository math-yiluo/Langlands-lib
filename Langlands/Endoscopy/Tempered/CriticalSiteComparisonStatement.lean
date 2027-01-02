import Langlands.Endoscopy.Tempered.CriticalPredictionsStatement
import Langlands.Stabilization.StandardModel.SiteComparison

/-! # Ordinary comparison on the finite cover of a critical row -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic
open Langlands.Stabilization
open Langlands.Stabilization.Global HeckeSpectrum Spectral
open Filter Langlands.TraceFormula.TwistedDiscrete
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Endoscopy.Global Spectral.AdelicTwist.Stability

namespace Langlands.Endoscopy.Tempered
open StandardModel Coefficient FibreComparison LevelComparison HeckeDiagram
open CriticalTrace Langlands.Endoscopy.Rigid.Global ParameterDatum LocalSign ParameterImage
open Langlands.Global.AdelicFunctoriality WeakGlobalization
universe B V₁ p₁ r₁ u₁ v₁ w₁ r i l k z uχ
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000

/-- At a site of the determinant cover, compare the principal prediction
on products at the distinguished finite place. The test reduces to vanishing
on a regular plane parameter. The two lower families then supply the
regrouping at this very site for the prediction used in the twisted sum. -/
def CriticalSiteComparisonStatement : Prop :=
  SiteComparisonStatement.{B,V₁,p₁,r₁,u₁,v₁,w₁,r,i,l,k} →
  SiteRegroupStatement.{B,V₁,p₁,0,0,r₁,u₁,v₁,w₁,r} →
  SiteInductionStatement.{p₁,0,0,0,i,l} → LeviTraceStatement.{0,0,max p₁ i,l} →
  LeviProjectionStatement.{i,0} →
  SymmetricSiteTransferStatement.{V₁,r,p₁,k,0,r₁,u₁} → SitePredictionStatement.{V₁,r,p₁} →
  OrbitComponentsStatement → EmbeddedPrincipalStatement.{0,V₁} → SiteWeightStatement →
  DatumTransportStatement.{0,0} → HeckeKernelsStatement.{0} → KerOneStatement →
  SiteEmbeddedStatement.{V₁,r} → EmbeddedClassesStatement.{0,V₁} → EllipticClassesStatement.{0} →
  DatumStabilizerStatement.{0,V₁} → EmbeddedOrbitStatement.{0,V₁} → EmbeddedQuotientStatement.{0,V₁} →
  SiteOrbitsStatement.{V₁,0,0,r} → EllipticDatumStatement.{0,V₁,r} → ParameterDatumStatement.{0,V₁} →
  LevelResolutionStatement.{p₁,0,0,0,0,0,0} → FibreSignsStatement.{0,V₁,r,0,0} →
  SpectralSignStatement.{0,V₁,0} → ParameterImageStatement.{0,V₁,0} →
  DatumClassStatement.{0,V₁} → DatumSignStatement.{0,V₁,0} →
  LocalSignRestrictionStatement.{0,V₁,0,0,r} → FixedSignStatement.{0,V₁,0,0} →
  TensorTypesStatement.{V₁} → TensorMultiplicityStatement.{V₁} → AdjointSpectrumStatement.{0,V₁} →
  EigenCopiesStatement.{0,V₁} → EndoscopicSignStatement.{0,V₁,0,V₁,0} →
  FibreDescentStatement.{0,V₁} → FixedTorusStatement →
  ∀ {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
    {C : CuspidalData.{B}} {n : ℕ} {X : HeckeStage F} {Φ : HeckeParameter X E C n}
    {Idx : Type u₁} {A : Diagram.{r₁,u₁} F Idx} {D : HeckeDiagram A}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w₁}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v₁,w₁} T K ram I}
    {B : AdelicEndoscopicFamily.{v₁,w₁,v₁,w₁,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} {O : AutomorphicModel X.D}
    (Y : P.SpectralExpansion Φ N d O) {Z : P.SimpleSites} {R : HeckeRanks F E C}
    (Q : Z.Spectra Φ R) (h : D.Inputs) (φ : LinearParameters C n)
    (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{0,V₁,0}) (σ : SigmaStatement),
    let J := Z.family Φ h Y.W'
    let t := Φ.t φ
    let c := Φ.c φ
    let ht := Φ.t_nonneg φ
    ∀ {Ω : Type uχ} [AddCommGroup Ω] (χ : SiteParity.Data C J.simple Ω)
      (e : J.simple) (U₀ : Finset J.simple) (_cov : Cover J φ χ e U₀) (double : Prop)
      (M : ∀ j : J.simple, j ∈ U₀ → J.system.Test j.val →ₗ[ℂ] ℂ)
      (j : J.simple) (hj : j ∈ U₀),
    ∀ {R₀ : Type V₁} [Group R₀] {ψ : ParameterImage (datumLGroup (J.datum j.val)) R₀}
      {p : FinitePlace F} (L : ComponentForms ψ (P.system.Y j.val).D (J.σ j.val) p),
    let G := J.stage j
    let q := G.T.transfer.val
    let U := Z.properSystem Φ R h j t ht (Q.products j t ht) Y.expansions
    let _ := Z.affine j.val
    let _ := Z.finiteType j.val
    let a := Q.model j
    let H := outerStabilizer (J.datum j.val) ψ
    let M₀ := predict J U₀ e double M
    let m := if j = e ∨ double then M j hj else 0
    let c₀ := (H.index : ℂ) * ((Nat.card ψ.Components : ℂ)⁻¹ * σ.constants (neutral L.barred.group))
    let products := ∀ f g, m ((P.system.Y j.val).D.prodAt (J.σ j.val) (.inr p) L.split f g) =
      c₀ * (L.endoHere 1 f * L.endoAway 1 g)
    ψ.Generic →
    (M₀ j = SitePrediction.form (Z := G.X) L hs ha σ.constants H ↔ products) ∧
    (∀ {I : Type z} [Fintype I] {s : Signs I}, s.Pattern .regular → PlaneBlocks s ψ →
      c₀ = 0 ∧ (products ↔ m = 0)) ∧
    (products →
    (datumLGroup (J.datum j.val)).IsReductiveModel → CenterSemisimple (datumLGroup (J.datum j.val)) →
    IsPreconnected (kernelImage ψ) → ParameterDatum.Split ψ → EllipticDatum.Bases ψ L.barred →
    ∀ (U₀ : LocalSign.Values.{0,r} F) (a₀ : LocalSign.Maps U₀ R₀), LocalSign.Uses U₀ a₀ L.roots →
    ∀ W : Fibres L, (∀ x, FibreDescent.Operator (Z := G.X) L W x) →
      (∀ x, (W.reps x).Nonempty → Nonempty (FibreDescent.Endoscopic (Z := G.X) L W x)) →
    ∀ (A₀ : SiteRegroup.Normalizer.{V₁,p₁,0} (Z := G.X) L W hs ha H),
      let _ := A₀.fn
      let _ := A₀.fm
      (∀ f : J.system.Test j.val, ∃ᶠ V : Finset (FinitePlace F) in atTop,
        ∀ (hv : G.X.V ⊆ V) (fV : G.X.Level V), includeLevel fV = ⟨f.val, f.property.1⟩ →
        let δ := a.discrete.level V hv
        ∃ D₀ : SiteInduction.Lower.{p₁,0,0,0,i} a.H δ (δ.fibre (q ∘ classOf) t c)
          A₀.lifts A₀.d A₀.r₀ A₀.ε (A₀.value f), D₀.Realizes.{p₁,0,0,0,i,l} fV) →
      (∀ R' : SiteEmbedded.Realization (Z := G.X) L W hs ha U₀ a₀, R'.Factors →
        ∃ N' : SiteTransfer.Lower.{V₁,r,p₁,k} R' A₀.lifts.L U.B U.σ,
        N'.Multiplicity σ.constants U.C' (fun e => q ∘ (U.B.M e).T.transfer.val) c ∧ N'.Characters ∧
        ∀ e (i' : N'.I e), SiteWeight.Cyclic (A.link (P.site j.val) e).rep ∧
          SiteWeight.Matched (R'.family.entry (N'.index e i')).D (A.link (P.site j.val) e).rep) →
      ((onSupport.{B,V₁,p₁,0,0,r₁,u₁,v₁,w₁} Y Q h φ hs ha σ M₀).chosen
        χ.character e).regroup j L)

end Langlands.Endoscopy.Tempered
