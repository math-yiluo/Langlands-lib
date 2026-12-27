import Langlands.Stabilization.Global.HeckeCanonical
import Langlands.Stabilization.Global.HeckeHypothesisProof
import Langlands.Stabilization.Global.HeckeAlignment
import Langlands.Stabilization.Spectral.Theorem.SpectralStabilization

/-! # The twisted comparison from the induction step of MW X.8.1 -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 4400000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Endoscopy.Global Langlands.Endoscopy.TransferFactor.Global

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral HeckeRegroup HeckeOrigin HeckeRealization
open Spectral.AdelicTwist.Stability Spectral.Theorem Coefficient

universe r u v w q t z

namespace HeckeDiagram.Twisted
variable {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
  {D : HeckeDiagram A} {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
  {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
  {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} (P : D.Twisted B)

/-- The diagram, local normalizations and discrete model, before applying
spectral stabilization. No pair identity is part of these data. -/
structure ComparisonData (N : AdelicSpectralNorms T) (d : I → ℂ) where
  chart : X.TestChart T K
  model : AdelicDiscreteModel T
  reference : Label F X.G model.induction.hsmooth
  realizes : model.Realizes K S N d
  traces : model.family.HasCanonicalTraces
  inversion : ∀ x ∈ canonicalSubgroup F X.G, X.D.θ x = x⁻¹
  aligned : HeckeTransferred.Alignment X B d
  endoscopy : B.Inputs N
  norms : PreservesSize B N
  admissible : P.system.Admissible
  ordinary : D.Inputs
  charts : ChartFamily.{r,u,v,w} D
  linked : Linked charts
  reads : ∀ j, P.SourceChart charts j
  ε : TorusRootNumbers F
  artin : HasArtinProduct ε
  data : B.J → HeckeWhittaker.Data F
  unramified : ∀ j, HeckeNormalization.Contains ((data j).epsilon ε) (B.source j).tests.bad

omit [IsAffineHom X.G.X.hom] in
theorem order_eq : componentOrder (kappaG B.L) = P.modelOrder := by
  suffices ∀ c, HeckeCentre.Model B.L c → componentOrder (kappaG B.L) = c from
    this _ P.model
  rintro _ (⟨n, hn, e, he, hl, ht⟩ | ⟨n, hn, H, hH, e, he, hl, ht⟩ |
    ⟨m, disc, hd, e, hl, _, _⟩)
  · exact (kappaOrders.1 B.L n hn e he hl ht).2
  · exact (kappaOrders.2.1 B.L n hn H hH e he hl ht).2
  · exact (kappaOrders.2.2.1 B.L m disc hd e hl).2

def Coefficients : Prop :=
  componentOrder (kappaG B.L) = P.modelOrder ∧
  ∀ j, let G := B.globalData j
    HeckeCentre.corrected G = mwCoefficient G ∧
    mwCoefficient G = arthurCoefficient G ∧
    mwCoefficient G = (P.modelOrder : ℚ)⁻¹ * ksCoefficient G ∧
    mwCoefficient G = HeckeCentre.weight (B.datum j).datum P.modelOrder ∧
    P.system.iota j = B.weight j

omit [IsAffineHom X.G.X.hom] in
theorem coefficients (hw : ∀ j, P.system.iota j = B.weight j) : P.Coefficients := by
  refine ⟨P.order_eq, fun j => ?_⟩
  have L := HeckeCanonical.laws.{r,u,v,w}.centre
  have h := L.weights L.comparison L.determinant L.kernel L.indices L.even L.orders
    L.cyclic L.products (B.globalData j) P.reductive (P.cartan j)
  have e := (h.2 P.modelOrder P.model).2.2.2.2
  exact ⟨h.1, e.1, e.2.1, (e.2.2 (P.ambient j) (P.source j)).2, hw j⟩

namespace ComparisonData
variable {P} {N : AdelicSpectralNorms T} {d : I → ℂ} (U : P.ComparisonData N d)

theorem orbital (j : B.J) : P.OrbitalCharts j ((U.data j).epsilon U.ε) :=
  P.orbitalCharts_of_linked U.linked U.endoscopy (U.reads j) (U.unramified j)

theorem product (j : B.J) : HasFiniteProduct ((U.data j).epsilon U.ε) 1 :=
  let L := HeckeCanonical.laws.{r,u,v,w}
  (L.whittaker L.product (U.data j) U.ε U.artin).1

/-- A common radius form, identified on every test and on every display
of the contributing pairs. -/
structure Comparison where
  e : X.D.space ≃ T.Test
  L : ℝ → X.D.space →ₗ[ℂ] ℂ
  R : ℝ → X.U.LevelParts X.D
  evaluation : ∀ f, HeckeHypothesis.Evaluation B U.model N d L f (e f)
  radius : ∀ s f, L s f = piece S N d s (e f)
  expansion : ∀ s, ExpandsAt X.V (L s) (R s)
  stabilization : P.system.Stabilizes L R P.forms
  identity : ∀ s, 0 ≤ s → P.Identity s (L s)
  display : ∀ V (a : Display (X := X) S d V) s,
    (levi U.chart U.model U.reference).AtRadius (joint U.chart N a) s (L s) ∧
    ∃ Q, HeckeDisplayed.AtShell e N a s (L s) Q ∧
      ∀ f, R s V f = (Q f).mapDomain (family N a s)

def Conclusion : Prop :=
  Subsingleton U.model.A ∧ P.Transfers ∧ P.Coefficients ∧
  (∀ j, HasFiniteProduct ((U.data j).epsilon U.ε) 1 ∧
    P.OrbitalCharts j ((U.data j).epsilon U.ε)) ∧
  S.trace d = B.distribution ∧ B.SpectralIdentity d ∧ B.TraceIdentity U.model ∧
  d = B.coefficients ∧ Nonempty U.Comparison

theorem of_pairs (hr : HeckeRealizationStatement.{v,w}) (hl : HeckeRealization.Laws.{v,w})
    (hp : B.SpectralIdentity d) : U.Conclusion := by
  let H := HeckeCanonical.laws.{r,u,v,w}
  let a := HeckeTransferred.display U.chart U.aligned hp
  obtain ⟨_, e, he, _⟩ := H.chart H.levels H.unit X T K U.chart
  obtain ⟨L, R, hL, hR, hlev, _⟩ := hr hl H.trace.unit H.trace.finite H.trace.regroup
    H.origin H.fixed U.chart U.model U.reference e he S N d U.inversion U.realizes a
    (fun V hV => HeckeCanonical.bounds U.chart U.model U.reference N U.traces (a V hV))
  obtain ⟨hA, hd, ht, hM, hP, _, hw, hi, hs⟩ := heckeHypothesis H P U.chart U.model
    U.reference N d L R U.ε U.artin (fun j => ⟨U.data j, U.orbital j⟩) U.inversion
    U.ordinary U.admissible (fun s _ => hR s) U.realizes hlev U.endoscopy U.norms hp
  refine ⟨hA, hP, P.coefficients hw, fun j => ⟨U.product j, U.orbital j⟩, ht, hp, hM, hd,
    ⟨e, L, R, ?_, hL, hR, hs, hi, ?_⟩⟩
  · intro f
    exact HeckeHypothesis.evaluation_of_radius B U.model H N d L f (e f) (he f)
      U.realizes U.endoscopy hM (fun s _ => hL s f)
  · intro V b s
    obtain ⟨Q, hQ, hmap, hrad⟩ := HeckeTransferred.all_displays H hl a U.chart U.model
      U.reference e he N U.inversion U.realizes L R hL hR b s
    exact ⟨hrad (HeckeCanonical.bounds U.chart U.model U.reference N U.traces b), Q, hQ, hmap⟩

theorem from_formula (hmw : SpectralStabilizationStatement.{v,w,v,w,0,q,t,z})
    (hd : Descent.TripletDescentStatement.{0,0,0,0,0})
    (hr : HeckeRealizationStatement.{v,w}) (hl : HeckeRealization.Laws.{v,w})
    (W : Formula.{v,w,v,w,0,q} B d) (hi : W.Induction)
    (hs : Formula.Separation.{v,w,v,w,0,q,t,z} W N) :
    U.Conclusion ∧ ∀ V hV g hg, (W.expansion V hV g hg).difference = 0 ∧
      (W.geometry V hV).difference g = 0 := by
  obtain ⟨_, hp, _, _, hz⟩ := hmw hd U.model N d W U.realizes U.endoscopy P.full hi hs
  exact ⟨U.of_pairs hr hl hp, hz⟩

end ComparisonData
end HeckeDiagram.Twisted

/-- Apply MW X.8.1 to the same family, discrete model and coefficients as
in the Hecke comparison, including in the exceptional case. -/
def HeckeFromMWStatement : Prop :=
  SpectralStabilizationStatement.{v,w,v,w,0,q,t,z} →
  Descent.TripletDescentStatement.{0,0,0,0,0} →
  HeckeRealizationStatement.{v,w} → HeckeRealization.Laws.{v,w} →
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} (U : P.ComparisonData N d)
    (W : Formula.{v,w,v,w,0,q} B d), W.Induction →
    Formula.Separation.{v,w,v,w,0,q,t,z} W N →
    U.Conclusion ∧ ∀ V hV g hg, (W.expansion V hV g hg).difference = 0 ∧
      (W.geometry V hV).difference g = 0

end Langlands.Stabilization.Global
