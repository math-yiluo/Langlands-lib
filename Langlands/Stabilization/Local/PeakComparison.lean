import Langlands.Stabilization.Local.CentralIterates
import Langlands.Stabilization.Local.PeakHecke

/-! # From the translated comparison to individual discrete pairs -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
open AlgebraicGeometry CategoryTheory MeasureTheory Filter
open scoped CategoryTheory.MonObj FourierTransform Topology RealInnerProductSpace
open Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.Stabilization.Spectral

namespace Langlands.Stabilization.Local.PeakComparison

open Descent Weighted PadicInduction AdelicInduction
open PeakHecke PeakPassage LeviPeak CentralComparison EndoscopicFrequency
universe v w v' w' u

/-- Comparison data for one Hecke insertion, at a possibly enlarged set
of places. The multiplier is common to both actions. The comparison of
full expansions is required only once integrability and summability hold. -/
def AtLevel {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M} (R : ProperLeviMap D E)
    {K : AdelicLevels F G} {ram : Finset (FinitePlace F)} {I : Type w}
    {S : AdelicSpectrum.{v,w} D K ram I} (B : AdelicEndoscopicFamily.{v,w,v',w',u} S)
    (P : AdelicDiscreteModel D) (d : I → ℂ) (L : AdelicDiscreteModel E)
    (J : AdelicLevels F M) (W : Finset (FinitePlace F)) (f : D.Test)
    (ν : CanonicalInfinitesimalCharacter F G D.smooth) : Prop :=
  ∃ (g : P.A → D.Test) (k : P.A → B.Matches W)
    (m : CanonicalInfinitesimalCharacter F G D.smooth → ℂ) (a : ℕ → P.A → D.Test)
    (h : P.A → ℕ → Cut L) (ξ : Labels E J W → L.A → CanonicalInfinitesimalCharacter F G D.smooth)
    (x : ℂ),
  g 0 = f ∧ Twists P g ∧
  (∀ p j, (B.source j.val).tests.IsMatch W (g p) (k p j)) ∧
  (∀ j : ↥(B.E W), Regular (B.source j.val).spectrum (B.source j.val).stable (fun p => k p j)) ∧
  Iterates S (P := P) g m a ∧ (∀ n p, IsUnitOff K.L W (a n p).val) ∧
  m ν = 1 ∧ (∀ p χ, S.traceAt d χ (g p) ≠ 0 ∨ S.traceAt B.coefficients χ (g p) ≠ 0 →
    χ ≠ ν → ‖m χ‖ < 1) ∧
  (∀ X, Absolute (h X 0) J W) ∧
  (∀ j, (∃ X p, frequency (h X 0) j p ≠ 0) → (∀ p, ‖m (ξ j p)‖ ≤ 1) ∧
    ∀ᵐ p : L.A, Tendsto (fun n : ℕ => m (ξ j p) ^ n) atTop (𝓝 0)) ∧
  (∀ X n (j : Labels E J W), Integrable (height (h X n) j) ∧ ContinuousAt (height (h X n) j) 0 ∧
    ∀ p, frequency (h X (n+1)) j p = m (ξ j p) * frequency (h X n) j p) ∧
  x ≠ 0 ∧ ∀ X : P.A, ∀ b : ℕ → P.A → D.Test,
    (∀ n p y, (b n p).val y = (𝐞 ⟪p, X⟫ : ℂ) * (a n p).val (y * P.B.lift X)) →
    (∀ p, (b 0 p).val = translate P f X p) → Iterates S (P := P) (b 0) m b →
    (∀ n p, IsUnitOff K.L W (b n p).val) →
    ∀ n, Summable (fun j : Labels E J W => height (h X n) j 0) →
    ∃ (l : P.A → B.Matches W) (Q : ComparisonDomain) (Z : ∀ i : ↥W, AtLevi R i.val)
      (H : B.Intervals) (T : P.A → Expansion B W),
    (∀ p j, (B.source j.val).tests.IsMatch W (b n p) (l p j)) ∧
    FiniteRows Q Z H ∧ InfiniteRows H ∧ (∀ p, Hypotheses Q Z (T p)) ∧
    (∀ p, H.GeometricInduction → (T p).LocalComparison) ∧
    let D' := fun p => difference B d (b n p) (l p) (T p)
    Integrable D' → (∫ p, D' p) = x * ∑' j : Labels E J W, height (h X n) j 0

/-- Conditional spectral passage of X.7.2, including the last separation
of the outside character at the original set of places. -/
def Statement : Prop :=
  CentralIterates.Statement.{v,w,v',w',u} → PeakHecke.Statement.{v,w,v',w',u} →
  CentralComparison.Statement.{v,w,v',w',u} → HeightModulation.Statement.{v,w} →
  CentralTransfer.Statement.{v,w,v',w',u} → CentralDiscrete.Statement.{v,w} →
  CentralCharacter.Statement.{v,w} → CentralCharacter.Statement.{v',w'} →
  AdelicInduction.Statement.{v,w,v',w',u} → PadicInduction.Statement →
  TripletDescentStatement.{0,u,u,u,u} →
  EndoscopicFrequency.Statement.{v,w,v',w',u} → CompactSpectrum.Statement →
  AmbientFourier.Statement.{v,w} → AdelicDiscreteDecompositionStatement.{v,w,v',w',u} →
  AdelicPairTraceStatement.{v,w,v',w',u} →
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
      ∀ ν, D.IsHermitian ν → ∃ W, V ⊆ W ∧ AtLevel R B P d L J W r ν) →
    (∃ k : B.Matches V, B.MatchesTest V f k) ∧
    ∀ ν c, S.trace (S.part d V ν c) f = S.trace (B.atPair V ν c) f ∧
      ∀ k : B.Matches V, B.MatchesTest V f k → P.value K V ν c f 0 = B.pairTrace k ν c

end Langlands.Stabilization.Local.PeakComparison
