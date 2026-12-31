import Langlands.Stabilization.Local.TraceInsertion

/-! # Peak multipliers and the separate trace formulas of MW X.7.2 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4500
open AlgebraicGeometry CategoryTheory MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical FourierTransform Topology RealInnerProductSpace
open Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.Stabilization.Spectral

namespace Langlands.Stabilization.Local.InsertedTests

open Descent Weighted PadicInduction AdelicInduction
open PeakHecke PeakPassage LeviPeak CentralComparison EndoscopicFrequency
universe v w v' w' u

open PeakOrbit

/-- The named geometry, spectral and analytic results used for this implication. -/
structure Inputs : Prop where
  comparison : TraceInsertion.Statement.{v,w,v',w',u}
  geometric : GeometricComparison.Statement
  localResults : GeometricComparison.Inputs
  scalar : InsertionScalar.Statement
  spectral : SpectralInsertion.Statement.{v,w,v',w',u}
  peak : PeakComparison.Statement.{v,w,v',w',u}
  orbit : PeakOrbit.Statement.{v,w,v',w',u}
  central : CentralIterates.Statement.{v,w,v',w',u}
  hecke : PeakHecke.Statement.{v,w,v',w',u}
  translate : CentralComparison.Statement.{v,w,v',w',u}
  modulation : HeightModulation.Statement.{v,w}
  transfer : CentralTransfer.Statement.{v,w,v',w',u}
  discrete : CentralDiscrete.Statement.{v,w}
  character : CentralCharacter.Statement.{v,w}
  sourceCharacter : CentralCharacter.Statement.{v',w'}
  induction : AdelicInduction.Statement.{v,w,v',w',u}
  localInduction : PadicInduction.Statement
  descent : TripletDescentStatement.{0,u,u,u,u}
  frequency : EndoscopicFrequency.Statement.{v,w,v',w',u}
  compactSpectral : CompactSpectrum.Statement
  fourier : AmbientFourier.Statement.{v,w}
  decomposition : AdelicDiscreteDecompositionStatement.{v,w,v',w',u}
  trace : AdelicPairTraceStatement.{v,w,v',w',u}

/-- A finite decomposition at a translated iterate. The ambient invariant
and each stable trace are evaluated separately on the summands. -/
structure Parts {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M} (R : ProperLeviMap D E)
    {K : AdelicLevels F G} {ram : Finset (FinitePlace F)} {I : Type w}
    {S : AdelicSpectrum.{v,w} D K ram I} (B : AdelicEndoscopicFamily.{v,w,v',w',u} S)
    (P : AdelicDiscreteModel D) (d : I → ℂ) {L : AdelicDiscreteModel E}
    (J : AdelicLevels F M) (W : Finset (FinitePlace F)) (h : Cut L)
    (b : P.A → D.Test) (Z : ∀ p, B.TraceExpansion false (S.trace d) W (b p))
    (A : ∀ i : ↥W, AtLevi R i.val) where
  size : ℕ
  test : Fin size → P.A → D.Test
  cut : Fin size → Cut L
  pieces : ∀ i p, B.TraceExpansion false (S.trace d) W (test i p)
  Y : ∀ i, TraceInsertion.Presentation.{v,w,v',w',u} R K J W (cut i)
  charts : ∀ i, (Y i).C.A = A
  ambient : ∀ i, TraceInsertion.Ambient (Y i).Q B P d (test i) (pieces i)
  sum_test : ∀ p y, (b p).val y = ∑ i, (test i p).val y
  sum_cut : ∀ y, h.h y = ∑ i, (cut i).h y
  sum_invariant : ∀ p, (Z p).invariant (b p) = ∑ i, (pieces i p).invariant (test i p)
  sum_stable : ∀ p j, (Z p).stable j ((Z p).g j) =
    ∑ i, (pieces i p).stable j ((pieces i p).g j)
  sum_height : ∀ j : Labels E J W, height h j 0 = ∑ i, height (cut i) j 0
  summable : ∀ i, Summable (fun j : Labels E J W => height (cut i) j 0)
  integrable : ∀ i, Integrable (fun p =>
    difference B d (test i p) (pieces i p).g (pieces i p).proper)

/-- Initial tests and shifts, and simultaneous realization of separating
multipliers at this level. The trace formulas concern the same iterates. -/
def Level {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M} (R : ProperLeviMap D E)
    {K : AdelicLevels F G} {ram : Finset (FinitePlace F)} {I : Type w}
    {S : AdelicSpectrum.{v,w} D K ram I} (B : AdelicEndoscopicFamily.{v,w,v',w',u} S)
    (P : AdelicDiscreteModel D) (N : AdelicSpectralNorms D) (d : I → ℂ) (L : AdelicDiscreteModel E)
    (J : AdelicLevels F M) (W : Finset (FinitePlace F)) (f : D.Test) : Prop :=
  ∃ (U : Set D.Test) (g : P.A → D.Test) (k : P.A → B.Matches W)
    (h₀ : P.A → Cut L) (s : Set (Labels E J W))
    (ξ : Labels E J W → L.A → CanonicalInfinitesimalCharacter F G D.smooth),
  g 0 = f ∧ Twists P g ∧ (∀ p, g p ∈ U) ∧
  (∀ p j, (B.source j.val).tests.IsMatch W (g p) (k p j)) ∧
  (∀ j : ↥(B.E W), Regular (B.source j.val).spectrum (B.source j.val).stable (fun p => k p j)) ∧
  (∀ X, Absolute (h₀ X) J W) ∧ (∀ X j p, frequency (h₀ X) j p ≠ 0 → j ∈ s) ∧
  (∀ j ∈ s, ImaginaryShift N (ξ j)) ∧ (∀ j ∈ s, ∀ p, D.IsHermitian (ξ j p)) ∧
  (∃ r : ℝ, ∀ j ∈ s, N.realSize (ξ j 0) ≤ r) ∧
  ∀ r : ℝ, 0 < r → ∀ ν, D.IsHermitian ν → N.realSize ν ≤ r →
    ∃ m, S.AdmitsMultiplier U m ∧ m ν = 1 ∧
      (∀ χ, D.IsHermitian χ → N.realSize χ ≤ r → χ ≠ ν → ‖m χ‖ < 1) ∧
      (∀ j ∈ s, Continuous (fun p => m (ξ j p))) ∧
    ∃ (a : ℕ → P.A → D.Test) (h : P.A → ℕ → Cut L),
    Iterates S (P := P) g m a ∧ (∀ n p, IsUnitOff K.L W (a n p).val) ∧
    (∀ X, h X 0 = h₀ X) ∧
    (∀ X n (j : Labels E J W), Integrable (height (h X n) j) ∧
      height (h X n) j = 𝓕⁻ (fun p => m (ξ j p) ^ n * frequency (h₀ X) j p)) ∧
    ∀ X : P.A, ∀ b : ℕ → P.A → D.Test,
    (∀ n p y, (b n p).val y = (𝐞 ⟪p, X⟫ : ℂ) * (a n p).val (y * P.B.lift X)) →
    (∀ p, (b 0 p).val = translate P f X p) → Iterates S (P := P) (b 0) m b →
    (∀ n p, IsUnitOff K.L W (b n p).val) →
    ∀ n, Summable (fun j : Labels E J W => height (h X n) j 0) →
    ∃ (Z : ∀ p, B.TraceExpansion false (S.trace d) W (b n p))
      (A : ∀ i : ↥W, AtLevi R i.val) (Q : ComparisonDomain) (H : B.Intervals),
      Nonempty (Parts R B P d J W (h X n) (b n) Z A) ∧
      FiniteRows Q A H ∧ InfiniteRows H ∧ (∀ p, Hypotheses Q A (Z p).proper) ∧
      ∀ p, H.GeometricInduction → (Z p).proper.LocalComparison

/-- Individual discrete pairs for each test satisfying the level conditions
after outside Hecke insertion and enlargement. -/
def Statement : Prop :=
  Inputs.{v,w,v',w',u} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M} (R : ProperLeviMap D E)
    {K : AdelicLevels F G} {ram V : Finset (FinitePlace F)} {I : Type w}
    {S : AdelicSpectrum.{v,w} D K ram I} (B : AdelicEndoscopicFamily.{v,w,v',w',u} S)
    (P : AdelicDiscreteModel D) (N : AdelicSpectralNorms D) (d : I → ℂ),
    P.Realizes K S N d → B.Inputs N → B.Exhausts false → ram ⊆ V →
    (∀ X, CentralTransfer.Compatible B (P.B.lift X)) →
    ∀ (_ : CountedDiscreteSpectrum P.induction.hsmooth
      (canonicalL2RightAction F G centralSplitTorusCharacter P.induction.hG))
      (_ : ∀ l, CountedDiscreteSpectrum P.induction.hsmooth (P.family.source P.inputs l).ρ)
      (L : AdelicDiscreteModel E) (J : AdelicLevels F M) (f : D.Test), IsUnitOff K.L V f.val →
    (∀ b (r : D.Test), r.val = insertAway K V f b →
      ∃ W, V ⊆ W ∧ Level R B P N d L J W r) →
    (∃ k : B.Matches V, B.MatchesTest V f k) ∧
    ∀ ν c, S.trace (S.part d V ν c) f = S.trace (B.atPair V ν c) f ∧
      ∀ k : B.Matches V, B.MatchesTest V f k → P.value K V ν c f 0 = B.pairTrace k ν c

#check Inputs
#check Parts
#check Level
#check Statement

end Langlands.Stabilization.Local.InsertedTests
