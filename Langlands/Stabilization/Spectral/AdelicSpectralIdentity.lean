import Langlands.Stabilization.Spectral.AdelicPairTrace
import Langlands.Stabilization.Spectral.AdelicTraceDetermination
import Langlands.Stabilization.Spectral.AdelicTraceReduction

/-! # Spectral stabilization at a pair of characters and the global trace difference -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Spectral

open Descent

universe v w v' w' u

namespace AdelicEndoscopicFamily

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w} {S : AdelicSpectrum.{v,w} D K ram I}
  (B : AdelicEndoscopicFamily.{v,w,v',w',u} S)

/-- X.5.9 (1) in the common basis of irreducible twisted characters. -/
def SpectralIdentity (d : I → ℂ) : Prop :=
  ∀ V, ram ⊆ V → ∀ ν c, S.part d V ν c = B.atPair V ν c

/-- First trace formulation in X.5.9, with outside units. -/
def UnitTraceIdentity (M : AdelicDiscreteModel D) : Prop :=
  ∀ V, ram ⊆ V → ∀ f : D.Test, IsUnitOff K.L V f.val →
    ∀ g : B.Matches V, B.MatchesTest V f g → ∀ ν c,
      M.value K V ν c f 0 = B.pairTrace g ν c

/-- Both test classes of X.5.9, allowing spherical insertions outside `V`. -/
def TraceIdentity (M : AdelicDiscreteModel D) : Prop :=
  ∀ V, ram ⊆ V → ∀ f : D.Test, IsUnitOff K.L V f.val ∨ SphericalTest K V f →
    ∀ g : B.Matches V, B.MatchesTest V f g → ∀ ν c,
      M.value K V ν c f 0 = B.pairTrace g ν c

end AdelicEndoscopicFamily

/-- Equivalences in X.5.9 and X.5.11. The multiplier input is needed only
for the passage from the summed discrete trace to spectral stabilization. -/
def AdelicSpectralIdentityStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} {K : AdelicLevels F G}
    {ram : Finset (FinitePlace F)} {I : Type w}
    {S : AdelicSpectrum.{v,w} D K ram I} (B : AdelicEndoscopicFamily.{v,w,v',w',u} S)
    (M : AdelicDiscreteModel D) (N : AdelicSpectralNorms D) (d : I → ℂ),
    M.Realizes K S N d → B.Inputs N → B.Exhausts false →
    (B.SphericalLifts → ∀ V, ram ⊆ V → ∀ f : D.Test,
      IsUnitOff K.L V f.val ∨ SphericalTest K V f → ∃ g : B.Matches V, B.MatchesTest V f g) ∧
    (B.SpectralIdentity d ↔ d = B.coefficients) ∧
    (B.UnitTraceIdentity M ↔ B.SpectralIdentity d) ∧
    (B.TraceIdentity M ↔ B.UnitTraceIdentity M) ∧
    (S.AdmitsPeaks N Set.univ → (S.trace d = B.distribution ↔ B.SpectralIdentity d)) ∧
    (TripletDescentStatement.{0,u,u,u,u} →
      ∀ (H : B.Intervals), H.GeometricInduction →
      ∀ X : ∀ V, ram ⊆ V → ∀ f : D.Test, IsUnitOff K.L V f.val →
        B.TraceExpansion false (S.trace d) V f,
      (∀ V hV f hf, (X V hV f hf).WeightedTransfer H) →
      (∀ V hV f hf, (X V hV f hf).proper.SpectralInduction) →
      ((∀ V hV f hf, (X V hV f hf).difference = 0) ↔ S.trace d = B.distribution) ∧
      ((∀ V hV f hf, (X V hV f hf).discreteDifference = 0) ↔ S.trace d = B.distribution))

end Langlands.Stabilization.Spectral

#check Langlands.Stabilization.Spectral.AdelicSpectralIdentityStatement
#check Langlands.Stabilization.Spectral.AdelicEndoscopicFamily.SpectralIdentity
#check Langlands.Stabilization.Spectral.AdelicEndoscopicFamily.TraceIdentity
#check Langlands.Stabilization.Spectral.AdelicEndoscopicFamily.UnitTraceIdentity
