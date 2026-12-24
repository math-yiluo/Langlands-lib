import Langlands.Stabilization.Global.HeckeTwisted
import Langlands.Stabilization.Global.HeckeTestChart
import Langlands.Stabilization.Global.HeckeWhittaker
import Langlands.Stabilization.Global.HeckeNormalization

/-! # Simultaneous matching on a sufficiently large level -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Endoscopy.Global Langlands.Endoscopy.TransferFactor.Global

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral HeckeRegroup HeckeNormalization
open Spectral.AdelicTwist.Stability

universe r u v w b k

namespace HeckeNormalization

/-- Passage from a match at a fixed level to the equality of orbital classes
for the rescaled rows. -/
theorem class_of_match {F : Type} [Field F] [NumberField F]
    {G J : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType J.X.hom]
    {D : AdelicTwist F G} {D' : AdelicTwist F J}
    {K : AdelicLevels F G} {K' : AdelicLevels F J}
    {ram : Finset (FinitePlace F)} {I : Type w} {S : AdelicSpectrum.{v,w} D' K' ram I}
    {A : D'.Stability} {M : TransferTests D K S A}
    {e : Place F → ℂˣ} (h : Valid e M)
    {V : Finset (FinitePlace F)} {f : D.Test} {g : D'.Test} (m : M.IsMatch V f g) :
    M.target.classOf _ (M.stable g) = h.inputs.onTests (M.ordinary f) := by
  obtain ⟨_, _, hb, x, y, hx, hxy, hy⟩ := m
  exact (h.inputs.matches_iff _ _).mp
    ⟨transferStage hb, x, y, hx, (h.matchesAt V hb x y).mpr hxy, hy⟩

end HeckeNormalization

variable {F : Type} [Field F] [NumberField F]
  {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {SpecIndex : Type w}
  {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram SpecIndex}

namespace HeckeDiagram.Twisted
variable {Index : Type u} {D₀ : Diagram.{r,u} F Index} {D : HeckeDiagram D₀}
  {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} (P : D.Twisted B)

/-- A common evaluation on the target orbital quotient. On the ambient side
use the rescaled rows. On the source side use the stable orbital class of an
arbitrary test and the ordinary comparison for that test alone. -/
def OrbitalCharts (j : B.J) (e : Place F → ℂˣ) : Prop :=
  let M := (B.source j).tests
  let Y := D.X (P.site j)
  HeckeNormalization.Contains e M.bad ∧
  ∃ L : M.target.Q (blocks (places M.bad)) →ₗ[ℂ] (Y.Regular → ℂ),
    (∀ (h : Valid e M) (f : X.D.space) (φ : T.Test), φ.val = f.val →
      (P.M j).orbital f = L (h.inputs.onTests (M.ordinary φ))) ∧
    ∀ g : (B.source j).twist.Test, ∃ y : Y.D.space,
      Aligned.{r,u,v,w,0} D (P.site j) y (sourceTest B j g) ∧
      Y.stable y = L (M.target.classOf _ (M.stable g))

/-- The transfer comparison for any representative at any matching level. -/
def Transfers : Prop :=
  ∀ (j : B.J) (f : X.D.space) (φ : T.Test), φ.val = f.val →
    ∀ V g, (B.source j).tests.IsMatch V φ g →
      ∃ y, (P.M j).Matches f y ∧ Aligned.{r,u,v,w,0} D (P.site j) y (sourceTest B j g)

end HeckeDiagram.Twisted

namespace HeckeLevi
variable {A : Type b} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A] {κ : Type k} (H : HeckeLevi X A κ)
  [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]

/-- The comparison of ambient labels and traces can be made at arbitrarily
large levels for the given test, independently of transfer. -/
def Cofinal (S : AdelicSpectrum.{v,w} T K ram SpecIndex)
    (N : AdelicSpectralNorms T) (d : SpecIndex → ℂ) (I : ℝ → X.D.space →ₗ[ℂ] ℂ) : Prop :=
  ∀ (f : X.D.space) (φ : T.Test), φ.val = f.val →
    ∃ᶠ V : Finset (FinitePlace F) in atTop, ∀ a : X.Level V, includeLevel a = f →
      IsUnitOff K.L V φ.val → H.AtTest I V a d S N φ

end HeckeLevi

/-- Whittaker matching is compatible with every transfer at a level.
For every ambient test one level works simultaneously for all active data. -/
def HeckeCoverageStatement : Prop :=
  HeckeTestChartStatement → HeckeLevelsStatement → AdelicUnitTestStatement →
  HeckeWhittakerStatement.{0,0} → Twisted.ProductStatement.{0,0} →
  HeckeNormalizationStatement.{v,w} → AdelicTransferTraceStatement.{v,w} →
  ∀ {F : Type} [Field F] [NumberField F]
    {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {A : Type b} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {κ : Type k} (H : HeckeLevi X A κ)
    [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {SpecIndex : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram SpecIndex}
    {Index : Type u} {D₀ : Diagram.{r,u} F Index} {D : HeckeDiagram D₀}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} (P : D.Twisted B)
    (N : AdelicSpectralNorms T) (d : SpecIndex → ℂ)
    (I : ℝ → X.D.space →ₗ[ℂ] ℂ) (ε : TorusRootNumbers F),
    HasArtinProduct ε → (∀ j, ∃ a : HeckeWhittaker.Data F, P.OrbitalCharts j (a.epsilon ε)) →
    X.TestChart T K → B.Inputs N → H.Cofinal S N d I →
    P.Transfers ∧ P.Covers H N d I

end Langlands.Stabilization.Global
