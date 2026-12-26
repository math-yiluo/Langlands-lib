import Langlands.Stabilization.Local.AdelicInduction
import Langlands.Stabilization.Spectral.AdelicDiscreteModel
import Langlands.Stabilization.Spectral.AdelicPairTrace
import Langlands.TraceFormula.TwistedDiscrete.NormalizedSlice
import Mathlib.Analysis.Fourier.Inversion

/-! # Central translations in the spectral reduction of X.7.2 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical RealInnerProductSpace FourierTransform
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Local.CentralComparison

open Spectral Descent Weighted PadicInduction AdelicInduction

universe v w v' w' u

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G}
  {K : AdelicLevels F G} {ram V : Finset (FinitePlace F)} {I : Type w}
  {S : AdelicSpectrum.{v,w} D K ram I}

/-- The difference of the spectral expansions, retaining the proper
terms and the stable traces on the individual matching functions. -/
def difference (B : AdelicEndoscopicFamily.{v,w,v',w',u} S) (d : I → ℂ)
    (f : D.Test) (k : B.Matches V) (T : Expansion B V) : ℂ :=
  S.trace d f + T.invariant - ∑ j : ↥(B.E V), B.weight j.val *
    ((B.source j.val).spectrum.trace (B.source j.val).stable (k j) + T.endoscopic j)

variable [IsAffineHom G.X.hom]

/-- Translation of the original test by the positive central lift,
followed by the same height modulation as before translation. -/
def translate (P : AdelicDiscreteModel D) (f : D.Test) (X p : P.A)
    (a : AdelicGroupPoints F G) : ℂ :=
  (𝐞 (-⟪P.B.height a, p⟫) : ℂ) * f.val (a * P.B.lift X)

/-- The spectral comparison with external phase, from cancellation of the
proper terms on each translate. -/
def Statement : Prop :=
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
    (∀ i, d i ≠ 0 ∨ B.coefficients i ≠ 0 → ∀ X, (S.rep i).rho (P.B.lift X) = 1) →
    ∀ g : P.A → D.Test, (∀ p, IsUnitOff K.L V (g p).val) →
    (∀ p a, (g p).val a = (𝐞 (-⟪P.B.height a, p⟫) : ℂ) * (g 0).val a) →
    ∀ X : P.A, ∃ h : P.A → D.Test,
      (∀ p, (h p).val = translate P (g 0) X p ∧ IsUnitOff K.L V (h p).val) ∧
      (∀ p, S.trace d (h p) - B.distribution (h p) =
        (𝐞 ⟪p, X⟫ : ℂ) * (S.trace d (g p) - B.distribution (g p))) ∧
      (∃ k : P.A → B.Matches V, ∀ p j,
        (B.source j.val).tests.IsMatch V (h p) (k p j)) ∧
      ∀ (k : P.A → B.Matches V), (∀ p j, (B.source j.val).tests.IsMatch V (h p) (k p j)) →
      ∀ (Q : ComparisonDomain) (A : ∀ i : ↥V, AtLevi R i.val)
        (H : B.Intervals) (T : P.A → Expansion B V),
      FiniteRows Q A H → InfiniteRows H → (∀ p, Hypotheses Q A (T p)) →
      (∀ p, H.GeometricInduction → (T p).LocalComparison) →
      (∀ p, difference B d (h p) (k p) (T p) = S.trace d (h p) - B.distribution (h p)) ∧
      (Integrable (fun p => S.trace d (g p) - B.distribution (g p)) →
        Integrable (fun p => difference B d (h p) (k p) (T p)) ∧
        (∫ p, difference B d (h p) (k p) (T p)) =
          𝓕⁻ (fun p => S.trace d (g p) - B.distribution (g p)) X)

end Langlands.Stabilization.Local.CentralComparison
