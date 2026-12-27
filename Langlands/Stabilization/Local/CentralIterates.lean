import Langlands.Stabilization.Local.CentralComparison
import Langlands.Stabilization.Local.CentralTransfer
import Langlands.Stabilization.Local.PeakPassage

/-! # Central translation after multiplier insertion -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj RealInnerProductSpace FourierTransform
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Local.CentralIterates

open Spectral Descent Weighted PadicInduction AdelicInduction
open PeakPassage LeviPeak CentralComparison

universe v w v' w' u

/-- Translate a sequence of multiplier iterates. Only the initial test
is assumed to vary by height modulation. Cancellation is applied at
each frequency of each translate separately. -/
def Statement : Prop :=
  CentralComparison.Statement.{v,w,v',w',u} → HeightModulation.Statement.{v,w} →
  CentralTransfer.Statement.{v,w,v',w',u} → CentralDiscrete.Statement.{v,w} →
  CentralCharacter.Statement.{v,w} → CentralCharacter.Statement.{v',w'} →
  AdelicInduction.Statement.{v,w,v',w',u} → PadicInduction.Statement →
  TripletDescentStatement.{0,u,u,u,u} →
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
    ∀ (g : P.A → D.Test) (m : CanonicalInfinitesimalCharacter F G D.smooth → ℂ)
      (a : ℕ → P.A → D.Test), Twists P g → Iterates S (P := P) g m a →
    (∀ n p, IsUnitOff K.L V (a n p).val) →
    ∀ X : P.A, ∃ b : ℕ → P.A → D.Test,
      (∀ n p y, (b n p).val y = (𝐞 ⟪p, X⟫ : ℂ) * (a n p).val (y * P.B.lift X)) ∧
      (∀ p, (b 0 p).val = translate P (g 0) X p) ∧
      Iterates S (P := P) (b 0) m b ∧
      ∀ n, (∀ p, IsUnitOff K.L V (b n p).val) ∧
        (∃ k : P.A → B.Matches V, ∀ p j,
          (B.source j.val).tests.IsMatch V (b n p) (k p j)) ∧
        ∀ (k : P.A → B.Matches V), (∀ p j, (B.source j.val).tests.IsMatch V (b n p) (k p j)) →
        ∀ (Q : ComparisonDomain) (A : ∀ i : ↥V, AtLevi R i.val)
          (H : B.Intervals) (T : P.A → Expansion B V),
        FiniteRows Q A H → InfiniteRows H → (∀ p, Hypotheses Q A (T p)) →
        (∀ p, H.GeometricInduction → (T p).LocalComparison) →
        let Δ := fun p => S.trace d (a n p) - B.distribution (a n p)
        let D' := fun p => difference B d (b n p) (k p) (T p)
        (∀ p, D' p = (𝐞 ⟪p, X⟫ : ℂ) * Δ p) ∧
        (Integrable Δ → Integrable D' ∧ (∫ p, D' p) = 𝓕⁻ Δ X)

end Langlands.Stabilization.Local.CentralIterates
