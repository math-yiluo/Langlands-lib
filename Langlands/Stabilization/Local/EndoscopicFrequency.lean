import Langlands.Stabilization.Local.AmbientFourier
import Langlands.Stabilization.Spectral.AdelicPairTrace

/-! # Frequency estimates through endoscopic transfer and subtraction -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Local.EndoscopicFrequency

open Spectral
universe v w v' w' u

/-- Control of the infinitesimal traces on a family of adelic tests
parametrized by a common frequency space. -/
def Regular {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} {K : AdelicLevels F G} {ram : Finset (FinitePlace F)} {I : Type w}
    (S : AdelicSpectrum.{v,w} D K ram I) (a : I → ℂ)
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] (g : A → D.Test) : Prop :=
  (∀ ν, Continuous (fun p => S.traceAt a ν (g p))) ∧
  (∃ b : CanonicalInfinitesimalCharacter F G D.smooth → ℝ,
    Summable b ∧ ∀ ν p, ‖S.traceAt a ν (g p)‖ ≤ b ν) ∧
  Integrable (fun p => ∑' ν, ‖S.traceAt a ν (g p)‖)

/-- Pass the estimates from matching stable source families to the
weighted transfer and the difference. Contractive multipliers preserve
continuity and integrability of the full difference. -/
def Statement : Prop :=
  HeightModulation.Statement.{v,w} → CompactSpectrum.Statement → AmbientFourier.Statement.{v,w} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} (P : AdelicDiscreteModel D)
    (_ : CountedDiscreteSpectrum P.induction.hsmooth
      (canonicalL2RightAction F G centralSplitTorusCharacter P.induction.hG))
    (_ : ∀ l, CountedDiscreteSpectrum P.induction.hsmooth (P.family.source P.inputs l).ρ)
    {K : AdelicLevels F G} {ram : Finset (FinitePlace F)} {I : Type w}
    {S : AdelicSpectrum.{v,w} D K ram I} (B : AdelicEndoscopicFamily.{v,w,v',w',u} S)
    (N : AdelicSpectralNorms D) (d : I → ℂ), P.Realizes K S N d → B.Inputs N →
    ∀ (V : Finset (FinitePlace F)) (g : P.A → D.Test) (k : P.A → B.Matches V),
    ram ⊆ V → LeviPeak.Twists P g → IsUnitOff K.L V (g 0).val →
    (∀ p j, (B.source j.val).tests.IsMatch V (g p) (k p j)) →
    (∀ j : ↥(B.E V), Regular (B.source j.val).spectrum (B.source j.val).stable (fun p => k p j)) →
    Regular S d g ∧ Regular S B.coefficients g ∧ Regular S (d - B.coefficients) g ∧
    ∀ (m : CanonicalInfinitesimalCharacter F G D.smooth → ℂ) (h : P.A → D.Test),
      (∀ p i, (S.rep i).integrated (h p) = m (S.infinitesimal i) • (S.rep i).integrated (g p)) →
      (∀ ν p, S.traceAt (d - B.coefficients) ν (g p) ≠ 0 → ‖m ν‖ ≤ 1) →
      Continuous (fun p => S.trace d (h p) - B.distribution (h p)) ∧
      Integrable (fun p => S.trace d (h p) - B.distribution (h p))

end Langlands.Stabilization.Local.EndoscopicFrequency
