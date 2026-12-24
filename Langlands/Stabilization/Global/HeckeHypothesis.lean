import Langlands.Stabilization.Global.HeckeOrigin
import Langlands.Stabilization.Spectral.AdelicSpectralIdentity

/-! # From the spectral identity on pairs to twisted stabilization at each radius -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Endoscopy.Global Langlands.Endoscopy.TransferFactor.Global

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral HeckeRegroup HeckeOrigin
open Spectral.AdelicTwist.Stability

universe r u v w

namespace HeckeHypothesis

/-- General results used in passing from the pair identity to the Hecke space. -/
structure Laws : Prop where
  centre : HeckeCentre.Laws
  trace : HeckeRegroup.Laws.{v,w,0}
  fixed : FixedRadiusStatement.{0,0,0}
  pairs : HeckePairSumStatement.{0,0,v,w}
  component : HeckeComponentStatement.{r}
  proper : HeckeProperStatement.{r,u}
  dictionary : HeckeDictionaryStatement.{r,v,w}
  ordinary : HeckeOrdinarySumStatement.{r,u,v,w,0}
  twisted : HeckeTwistedStatement.{r,u,v,w,0,0}
  chart : HeckeTestChartStatement
  levels : HeckeLevelsStatement
  unit : AdelicUnitTestStatement
  whittaker : HeckeWhittakerStatement.{0,0}
  product : Twisted.ProductStatement.{0,0}
  normalization : HeckeNormalizationStatement.{v,w}
  transfer : AdelicTransferTraceStatement.{v,w}
  coverage : HeckeCoverageStatement.{r,u,v,w,0,0}
  origin : HeckeOriginStatement.{v,w}
  identity : AdelicSpectralIdentityStatement.{v,w,v,w,0}

variable {F : Type} [Field F] [NumberField F]
  {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {SpecIndex : Type w}
  {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram SpecIndex}
  (B : AdelicEndoscopicFamily.{v,w,v,w,0} S) (M : AdelicDiscreteModel T)

/-- The zero-height coefficient uses the very same label as the unshifted
trace, including on the proper terms. -/
theorem atHeight_value [Subsingleton M.A] (V : Finset (FinitePlace F))
    (ν : CanonicalInfinitesimalCharacter F X.G T.smooth) (c : K.Character V) (φ : T.Test) :
    M.atHeight K V ν c φ 0 = M.value K V ν c φ 0 := by
  unfold AdelicDiscreteModel.atHeight AdelicDiscreteModel.value
  dsimp only
  rw [coefficient_zero, integral_at_zero M]

/-- The finite set of active data suffices to choose a simultaneous match. -/
theorem exists_match (h : AdelicDiscreteDecompositionStatement.{v,w,v,w,0})
    (N : AdelicSpectralNorms T) (hB : B.Inputs N) (V : Finset (FinitePlace F))
    (hV : ram ⊆ V) (φ : T.Test) (hφ : IsUnitOff K.L V φ.val) :
    ∃ g : B.Matches V, B.MatchesTest V φ g := by
  have a := ((h B N hB).2.2.1 V hV).2 φ hφ
  have e (j : ↥(B.E V)) := (a.2 j.val j.property).1
  exact ⟨fun j => (e j).choose, fun j => Or.inl (e j).choose_spec⟩

/-- The trace on a single Hecke function. The last two sums are iterated,
first over outside characters and then over the infinitesimal shell. -/
structure Evaluation (N : AdelicSpectralNorms T) (d : SpecIndex → ℂ)
    (I : ℝ → X.D.space →ₗ[ℂ] ℂ) (f : X.D.space) (φ : T.Test) : Prop where
  same : φ.val = f.val
  radius : ∀ t, 0 ≤ t → I t f = piece S N d t φ
  total : HasSum (fun t : {t : ℝ // 0 ≤ t} => I t.val f) (S.trace d φ)
  comparison : ∀ V, ram ⊆ V → IsUnitOff K.L V φ.val →
    (∃ g : B.Matches V, B.MatchesTest V φ g) ∧
    ∀ g : B.Matches V, B.MatchesTest V φ g →
      (∀ ν c, M.atHeight K V ν c φ 0 = B.pairTrace g ν c) ∧
      ∀ t, 0 ≤ t →
        HasSum (fun ν : Shell N t => ∑' c, M.value K V ν.val c φ 0) (I t f) ∧
        HasSum (fun ν : Shell N t => ∑' c, B.pairTrace g ν.val c) (I t f)

/-- Once the radius is identified, the pair comparison holds at *every*
level with the given outside units, independently of the display. -/
theorem evaluation_of_radius (L : Laws.{r,u,v,w}) [Subsingleton M.A]
    (N : AdelicSpectralNorms T) (d : SpecIndex → ℂ)
    (I : ℝ → X.D.space →ₗ[ℂ] ℂ) (f : X.D.space) (φ : T.Test) (hφ : φ.val = f.val)
    (hM : M.Realizes K S N d) (hB : B.Inputs N) (ht : B.TraceIdentity M)
    (h : ∀ t, 0 ≤ t → I t f = piece S N d t φ) :
    Evaluation B M N d I f φ := by
  have a := L.trace.regroup L.trace.unit L.trace.finite S N d hM.1 φ
  refine ⟨hφ, h, ?_, ?_⟩
  · have e : (fun t : {t : ℝ // 0 ≤ t} => I t.val f) =
        (fun t => piece S N d t.val φ) := funext fun t => h t.val t.property
    rw [e]
    exact a.2.1
  intro V hV hu
  refine ⟨exists_match B L.trace.decompose N hB V hV φ hu, ?_⟩
  intro g hg
  have eq := ht V hV φ (Or.inl hu) g hg
  refine ⟨fun ν c => (atHeight_value M V ν c φ).trans (eq ν c), ?_⟩
  intro t ht'
  have sum := ((a.2.2 t).2.1 V hV hu).2
  have e (ν : Shell N t) (c : K.Character V) :
      S.trace (S.part d V ν.val c) φ = M.value K V ν.val c φ 0 :=
    (hM.2 V hV ν.val c φ).2
  rw [h t ht']
  simp_rw [e] at sum
  refine ⟨sum, ?_⟩
  simp_rw [eq] at sum
  exact sum

/-- One display suffices for all radii of a given test. The cofinal condition
allows the outside units and the level of that test to be imposed together. -/
theorem radius_on_display (L : Laws.{r,u,v,w})
    (C : X.TestChart T K) (r₀ : Label F X.G M.induction.hsmooth)
    (N : AdelicSpectralNorms T) (d : SpecIndex → ℂ) (I : ℝ → X.D.space →ₗ[ℂ] ℂ)
    (hinv : ∀ z ∈ canonicalSubgroup F X.G, X.D.θ z = z⁻¹) (hM : M.Realizes K S N d)
    (levels : AtLevels C M r₀ N S d I)
    (f : X.D.space) (φ : T.Test) (hφ : φ.val = f.val)
    (event : ∀ᶠ V : Finset (FinitePlace F) in atTop,
      X.V ⊆ V ∧ f.val ∈ X.Level V ∧ IsUnitOff K.L V φ.val) :
    ∀ t, 0 ≤ t → I t f = piece S N d t φ := by
  obtain ⟨V, ⟨U, hu⟩, _, hf, hunit⟩ := (levels.and_eventually event).exists
  let a : X.Level V := ⟨f.val, hf⟩
  have origin := L.origin C M r₀ S N d hinv hM
  obtain ⟨p⟩ := (origin.2.1 V U a φ hφ).2 hunit
  intro t ht
  exact (L.pairs L.fixed L.trace.regroup L.trace.unit L.trace.finite (levi C M r₀)
    (joint C N U) S d hM.1 a φ p t (I t) (hu t ht)).2.2

end HeckeHypothesis

/-- Twisted stabilization for the three models of the centre, from the MW
spectral identity, with both the individual pair and radius comparisons. -/
def HeckeHypothesisStatement : Prop :=
  HeckeHypothesis.Laws.{r,u,v,w} →
  ∀ {F : Type} [Field F] [NumberField F]
    {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {SpecIndex : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram SpecIndex}
    {Index : Type u} {D₀ : Diagram.{r,u} F Index} {D : HeckeDiagram D₀}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} (P : D.Twisted B)
    (C : X.TestChart T K) (M : AdelicDiscreteModel T) (r₀ : Label F X.G M.induction.hsmooth)
    (N : AdelicSpectralNorms T) (d : SpecIndex → ℂ)
    (I : ℝ → X.D.space →ₗ[ℂ] ℂ) (R : ℝ → X.U.LevelParts X.D) (ε : TorusRootNumbers F),
    HasArtinProduct ε → (∀ j, ∃ a : HeckeWhittaker.Data F, P.OrbitalCharts j (a.epsilon ε)) →
    (∀ z ∈ canonicalSubgroup F X.G, X.D.θ z = z⁻¹) →
    D.Inputs → P.system.Admissible → (∀ t, 0 ≤ t → ExpandsAt X.V (I t) (R t)) →
    M.Realizes K S N d → AtLevels C M r₀ N S d I → B.Inputs N → PreservesSize B N →
    B.SpectralIdentity d →
    Subsingleton M.A ∧ d = B.coefficients ∧ S.trace d = B.distribution ∧
    B.TraceIdentity M ∧ P.Transfers ∧
    (∃ e : X.D.space ≃ T.Test, ∀ f, HeckeHypothesis.Evaluation B M N d I f (e f)) ∧
    (∀ j, P.system.iota j = B.weight j) ∧
    (∀ t, 0 ≤ t → P.Identity t (I t)) ∧ P.system.Stabilizes I R P.forms

end Langlands.Stabilization.Global
