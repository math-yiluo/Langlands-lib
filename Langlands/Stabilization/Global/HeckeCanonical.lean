import Langlands.Stabilization.Global.HeckeTransferred
import Langlands.Stabilization.Global.HeckeParameterSplit
import Langlands.Stabilization.Global.HeckeCorollaryProof
import Langlands.Stabilization.Global.HeckeLevelsProof
import Langlands.Stabilization.Global.HeckeTermProof
import Langlands.Stabilization.Global.HeckeSumProof
import Langlands.Stabilization.Global.HeckeComparisonProof
import Langlands.Stabilization.Global.HeckeSplitProof
import Langlands.Stabilization.Global.HeckeJointProof
import Langlands.Stabilization.Global.HeckeOrdinaryProof
import Langlands.Stabilization.Global.HeckeDiscreteProof
import Langlands.Stabilization.Global.HeckeHypothesisProof
import Langlands.Stabilization.Global.HeckeWeightProof
import Langlands.Stabilization.Global.HeckeKernelsProof
import Langlands.Stabilization.Global.HeckeRegroupProof
import Langlands.Stabilization.Global.HeckeSizeProof
import Langlands.Stabilization.Global.HeckePairSumProof
import Langlands.Stabilization.Global.HeckeComponentProof
import Langlands.Stabilization.Global.HeckeProperProof
import Langlands.Stabilization.Global.HeckeDictionaryProof
import Langlands.Stabilization.Global.HeckeOrdinarySumProof
import Langlands.Stabilization.Global.HeckeTwistedProof
import Langlands.Stabilization.Global.HeckeTestChartProof
import Langlands.Stabilization.Global.HeckeWhittakerProof
import Langlands.Stabilization.Global.HeckeNormalizationProof
import Langlands.Stabilization.Global.HeckeCoverageProof
import Langlands.Stabilization.Global.HeckeOriginProof
import Langlands.Stabilization.Global.HeckeBiInvariantProof
import Langlands.Stabilization.Global.KappaOrdersProof
import Langlands.Stabilization.Global.EvenCentreProof
import Langlands.Stabilization.Coefficient.ComparisonProof
import Langlands.Stabilization.Coefficient.KerOneProof
import Langlands.Stabilization.Coefficient.AutomorphismsProof
import Langlands.Stabilization.Coefficient.ArthurDeterminantProof
import Langlands.Stabilization.Spectral.AdelicDiscreteDecompositionProof
import Langlands.Stabilization.Spectral.AdelicLevelSumProof
import Langlands.Stabilization.Spectral.AdelicUnitSumProof
import Langlands.Stabilization.Spectral.AdelicTransferRealizationProof
import Langlands.Stabilization.Spectral.AdelicUnitTestProof
import Langlands.Stabilization.Spectral.AdelicTransferTraceProof
import Langlands.Stabilization.Spectral.AdelicSpectralIdentityProof
import Langlands.Stabilization.Spectral.AdelicTestTypesProof
import Langlands.Stabilization.Spectral.FixedRadiusProof
import Langlands.Endoscopy.Data.OutProof
import Langlands.Endoscopy.TransferFactor.GlobalTwistedProof
import Langlands.Stabilization.Spectral.CanonicalSeparation
import Langlands.Stabilization.Spectral.CharacterSpectrumProof
import Langlands.Stabilization.Spectral.InducedSliceProof
import Langlands.TraceFormula.TwistedDiscrete.InducingTraceProof
import Langlands.Analysis.TraceNormBoundsProof

/-! # Canonical trace class and the twisted comparison at a parameter -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 4200000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Endoscopy.Global Langlands.Endoscopy.TransferFactor.Global
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral HeckeRegroup HeckeOrigin HeckeRealization HeckeTransferred
open Spectral.AdelicTwist.Stability

universe r u v w z

namespace HeckeCanonical

/-- Collect the general coefficient, transfer and trace comparisons used
in passing from the identity on pairs to the identity at a radius. -/
theorem laws : HeckeHypothesis.Laws.{r,u,v,w} where
  centre := ⟨heckeWeight, Coefficient.mwArthurCoefficient, Coefficient.arthurDeterminant,
    Endoscopy.Data.outKernel_eq, Coefficient.automorphismIndices, evenFixedCentre,
    kappaOrders, Coefficient.kerOneFacts, heckeKernels⟩
  trace := ⟨heckeRegroup, heckeSize, adelicUnitSum, adelicLevelSum, adelicLevelSum,
    adelicTransferRealization, adelicDiscreteDecomposition⟩
  fixed := fixedRadius
  pairs := heckePairSum
  component := heckeComponent
  proper := heckeProper
  dictionary := heckeDictionary
  ordinary := heckeOrdinarySum
  twisted := heckeTwisted
  chart := heckeTestChart
  levels := heckeLevels
  unit := adelicUnitTest
  whittaker := heckeWhittaker
  product := Twisted.productFormula
  normalization := heckeNormalization
  transfer := adelicTransferTrace
  coverage := heckeCoverage
  origin := heckeOrigin
  identity := adelicSpectralIdentity

variable {F : Type} [Field F] [NumberField F]
  {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {SpecIndex : Type w}
  {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram SpecIndex}
  {d : SpecIndex → ℂ} {V : Finset (FinitePlace F)}

private theorem transport {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {a b : ℕ} {ha : SmoothOfRelativeDimension a G.X.hom}
    {hb : SmoothOfRelativeDimension b G.X.hom} (h : a = b)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ρ : Representation ℂ (AdelicGroupPoints F G) E} (R : CountedDiscreteSpectrum ha ρ) :
    Nonempty (CountedDiscreteSpectrum hb ρ) := by
  subst b
  exact ⟨R⟩

/-- Both estimates on every display follow from the ordinary canonical
discrete trace on the ambient group and the proper inducing Levis. -/
theorem bounds (C : X.TestChart T K) (M : AdelicDiscreteModel T)
    (r₀ : Label F X.G M.induction.hsmooth) (N : AdelicSpectralNorms T)
    (hc : M.family.HasCanonicalTraces) (U : Display (X := X) S d V) :
    Bounds (levi C M r₀) (joint C N U) := by
  let J := joint C N U
  let P := (levi C M r₀).terms V
  have hK : IsCompact (CanonicalSelectedTrace.outside (G := X.G) X.U.K V :
      Set (AdelicGroupPoints F X.G)) := by
    rw [← J.level]
    exact J.K.isCompact.image continuous_subtype_val
  have hL := K.eventual
  rw [C.level] at hL
  have hd : DistinctLabels J.labels V := by
    apply distinctLabels_of_zero_extension
    rintro ⟨_, a, _, rfl⟩ x hx
    simp only [heckeLabel, awayHeckeValue, dite_eq_right hx]
  have hθ : ∀ g ∈ canonicalSubgroup F X.G, M.B.θ g ∈ canonicalSubgroup F X.G := by
    obtain ⟨e, he⟩ := M.family.geometric.1
    intro g hg
    rw [he]
    exact map_mem_canonicalSubgroup e hg
  have hz : ∀ l x y, P.ρP l (M.B.lift x) y = y := fun l x =>
    (inducedSlice (M.family.P l)).2 (M.family.source M.inputs l) _ (M.B.lift_mem x)
      (M.B.fixed _ (M.B.lift_mem x) (M.B.theta_lift hθ x))
  obtain ⟨R₀⟩ := (nonempty_countedSpectrum_iff_canonicalTraceClass T.smooth).mpr hc.1
  let Q₀ : CountedDiscreteSpectrum T.smooth M.B.action :=
    ((characterSpectrum T.smooth _ M.B.ξ M.B.continuous_ξ M.B.normOne).2.2 R₀).choose
  have hp (l) : Nonempty (CountedDiscreteSpectrum T.smooth (P.ρP l)) := by
    obtain ⟨R⟩ := (InducingParabolic.inducingTrace (M.family.P l)
      (M.family.source M.inputs l).right (hc.2 l)).2.1
    obtain ⟨R'⟩ := transport (hb := T.smooth) M.dimension R
    exact ⟨((characterSpectrum T.smooth _ M.B.ξ M.B.continuous_ξ M.B.normOne).2.2 R').choose⟩
  have ht (f : X.Level V) := trace_estimates_of_countedSpectrum M.B X.U.K V hd hK hL
    P hθ hz Q₀ (fun l => (hp l).some) (X.D.toCompactTest C.central (includeLevel f))
  exact ⟨fun f => (ht f).1.absolute traceNormBounds,
    fun f j => ((ht f).2.1 j).absolute traceNormBounds⟩

section Parameters

variable {E : Type} [Field E] [NumberField E] [Algebra F E] {A : CuspidalData.{z}}
  {n : ℕ} (Φ : HeckeParameter X E A n)
  {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] {κ : Type} (H : HeckeLevi X Y κ)
  [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]
  {Idx : Type} (B : HeckeSystem X Idx)

/-- Separate the main and proper contributions before making any
assumption on discrete blocks or the number of blocks in the parameter. -/
def OnDisplay (J : HeckeJoint X V) (C : ℝ → X.U.ClassParts X.D)
    (C' : ℝ → B.Classes) (ψ : LinearParameters A n) : Prop :=
  H.Comparison.{0,0,0,0} J id (Φ.t ψ) (Φ.c ψ) (C (Φ.t ψ))
    (fun f => ∑' a : J.fibre (id ∘ classOf) (Φ.t ψ) (Φ.c ψ), H.main J f a.val) ∧
  (Φ.SeparatesBlocks → H.DiscreteBlocks Φ J → ψ.val.val.card ≠ 1 →
    ∀ f, H.ProperOnly Φ J B C C' ψ f)

theorem specialize (I : ℝ → X.D.space →ₗ[ℂ] ℂ) (R : ℝ → X.U.LevelParts X.D)
    (L : ℝ → B.Forms) (hs : B.Stabilizes I R L) :
    ∃ C R' C', B.Expansions I R L C R' C' ∧ B.Specializes Φ id C C' ∧
      (∀ M, Φ.Classifies M → (∀ t, 0 ≤ t → AutomorphicAt X.V M (R t)) → Φ.Single M R C) ∧
      ∀ W (J : HeckeJoint X W) ψ, H.AtRadius J (Φ.t ψ) (I (Φ.t ψ)) →
        OnDisplay Φ H B J C C' ψ := by
  have hc := heckeCorollary.{0,z} heckeLevels heckeDescent heckeTerm heckeSum heckeComparison Φ
  obtain ⟨C, R', C', hE, hS, hM⟩ := hc.2.1 B I R L hs
  refine ⟨C, R', C', hE, hS, hM, ?_⟩
  intro W J ψ hJ
  have ht := hc.1 ψ
  have h := (heckeSplit.{0,0,0,0} fixedRadius heckeJoint heckeOrdinary heckeLevels heckeDiscrete
    X H W J (Φ.t ψ) (I (Φ.t ψ)) (R (Φ.t ψ)) (C (Φ.t ψ)) hJ (hs.trace _ ht)
    (hE.trace _ ht) id (Φ.c ψ)).1
  exact ⟨h, fun hsep hd hn => H.properOnly_of_comparison Φ J B C C' hS ψ hsep hd hn h⟩

end Parameters

end HeckeCanonical

/-- Twisted stabilization and specialization at every parameter, with
canonical trace class on the group and its inducing Levi subgroups. -/
def HeckeCanonicalStatement : Prop :=
  HeckeTransferredStatement.{r,u,v,w} → HeckeRealizationStatement.{v,w} →
  HeckeDisplayedStatement.{v,w} → HeckeShellTypesStatement.{v,w} →
  HeckeConvolutionStatement.{v,w} →
  ∀ {F : Type} [Field F] [NumberField F]
    {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {SpecIndex : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram SpecIndex}
    {Index : Type u} {D₀ : Diagram.{r,u} F Index} {D : HeckeDiagram D₀}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} (P : D.Twisted B)
    (C : X.TestChart T K) (M : AdelicDiscreteModel T) (r₀ : Label F X.G M.induction.hsmooth)
    (N : AdelicSpectralNorms T) (d : SpecIndex → ℂ) (ε : TorusRootNumbers F),
    HasArtinProduct ε → (∀ j, ∃ a : HeckeWhittaker.Data F, P.OrbitalCharts j (a.epsilon ε)) →
    (∀ z ∈ canonicalSubgroup F X.G, X.D.θ z = z⁻¹) →
    D.Inputs → P.system.Admissible → M.Realizes K S N d → B.Inputs N → PreservesSize B N →
    Alignment X B d → B.SpectralIdentity d → M.family.HasCanonicalTraces →
    Subsingleton M.A ∧ d = B.coefficients ∧ S.trace d = B.distribution ∧
    B.TraceIdentity M ∧ P.Transfers ∧ (∀ j, P.system.iota j = B.weight j) ∧
    ∃ (I : ℝ → X.D.space →ₗ[ℂ] ℂ) (R : ℝ → X.U.LevelParts X.D) (e : X.D.space ≃ T.Test),
      (∀ f, HeckeHypothesis.Evaluation B M N d I f (e f)) ∧
      (∀ t f, I t f = piece S N d t (e f)) ∧ (∀ t, ExpandsAt X.V (I t) (R t)) ∧
      (∀ t, 0 ≤ t → P.Identity t (I t)) ∧ P.system.Stabilizes I R P.forms ∧
      (∀ V (U : Display (X := X) S d V) (t : ℝ),
        (levi C M r₀).AtRadius (joint C N U) t (I t) ∧
        ∃ Q, HeckeDisplayed.AtShell e N U t (I t) Q ∧
          ∀ f, R t V f = (Q f).mapDomain (family N U t)) ∧
      ∀ {E : Type} [Field E] [NumberField E] [Algebra F E] {A : CuspidalData.{z}}
        {n : ℕ} (Φ : HeckeParameter X E A n),
      ∃ W R' W', P.system.Expansions I R P.forms W R' W' ∧ P.system.Specializes Φ id W W' ∧
        (∀ O, Φ.Classifies O → (∀ t, 0 ≤ t → AutomorphicAt X.V O (R t)) → Φ.Single O R W) ∧
        ∀ V (U : Display (X := X) S d V) ψ,
          HeckeCanonical.OnDisplay Φ (levi C M r₀) P.system (joint C N U) W W' ψ

end Langlands.Stabilization.Global
