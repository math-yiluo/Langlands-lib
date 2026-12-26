import Langlands.Stabilization.Local.CentralCharacter
import Langlands.Stabilization.Local.CentralDiscrete
import Langlands.Stabilization.Spectral.AdelicPairTrace

/-! # Propagation of the central normalization through endoscopic transfer -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Local.CentralTransfer

open Spectral

universe v w v' w' u

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G}
  {K : AdelicLevels F G} {ram : Finset (FinitePlace F)} {I : Type w}
  {S : AdelicSpectrum.{v,w} D K ram I}

/-- Compatibility on matching tests at each level and the normalization
of the stable constituents on the source side. -/
def Compatible (B : AdelicEndoscopicFamily.{v,w,v',w',u} S) (z : AdelicGroupPoints F G) : Prop :=
  ∀ j, let R := B.source j
    ∃ z' ∈ canonicalSubgroup F R.H,
      (∀ i, R.stable i ≠ 0 → (R.spectrum.rep i).rho z' = 1) ∧
      ∀ V, ram ⊆ V → j ∈ B.E V → ∀ (f h : D.Test) (g k : R.twist.Test),
        R.tests.IsMatch V f g → IsUnitOff K.L V h.val →
        (∀ a, h.val (a * z) = f.val a) → (∀ a, k.val (a * z') = g.val a) →
        R.tests.IsMatch V h k

/-- The induction step for the centre in the ordinary and endoscopic
discrete terms, and hence in their stable subtraction. -/
def Statement : Prop :=
  CentralDiscrete.Statement.{v,w} → CentralCharacter.Statement.{v,w} →
  CentralCharacter.Statement.{v',w'} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} {K : AdelicLevels F G}
    {ram : Finset (FinitePlace F)} {I : Type w} {S : AdelicSpectrum.{v,w} D K ram I}
    (B : AdelicEndoscopicFamily.{v,w,v',w',u} S) (P : AdelicDiscreteModel D)
    (N : AdelicSpectralNorms D) (d : I → ℂ),
    P.Realizes K S N d → B.Inputs N → (∀ X, Compatible B (P.B.lift X)) →
    (∀ X (f h : D.Test), (∀ a, h.val (a * P.B.lift X) = f.val a) →
      (∀ V, ram ⊆ V → IsUnitOff K.L V f.val → IsUnitOff K.L V h.val →
        ∀ ν c, S.trace (B.atPair V ν c) h = S.trace (B.atPair V ν c) f) ∧
      (∀ ν, S.traceAt B.coefficients ν h = S.traceAt B.coefficients ν f) ∧
      B.distribution h = B.distribution f) ∧
    (∀ i, d i ≠ 0 ∨ B.coefficients i ≠ 0 → ∀ X, (S.rep i).rho (P.B.lift X) = 1) ∧
    ∀ i, (d - B.coefficients) i ≠ 0 → ∀ X, (S.rep i).rho (P.B.lift X) = 1

end Langlands.Stabilization.Local.CentralTransfer
