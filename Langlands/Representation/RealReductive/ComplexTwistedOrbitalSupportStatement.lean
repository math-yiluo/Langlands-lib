import Langlands.Representation.RealReductive.CartanTubeNeighborhoodStatement
import Langlands.Representation.RealReductive.Instances.Unitary
import Langlands.Representation.RealReductive.TwistedConjugacyInKStatement
import Langlands.Shimura.Unitary.HarrisClozelRegularTwistedOrbitClosed

/-! # Twisted orbits and small Cartan tubes on the complex general linear group -/

namespace Langlands.RealReductive

open Langlands.QuotientIntegration Langlands.Shimura Langlands.Shimura.ClozelRealPlace
  Langlands.TraceFormula MeasureTheory

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A twisted orbit with regular norm meets the compact unitary group exactly when the norm
is elliptic. A sufficiently small Cartan tube misses any fixed regular nonelliptic orbit. -/
def ComplexTwistedOrbitalSupportStatement (n : ℕ) : Prop :=
  ∀ (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) (J : Matrix (Fin n) (Fin n) ℂ), star J = J →
    (∀ X : MatrixAlgebra n, σ X () = J * star (X ()) * J) →
  ∀ δ : ComplexGroup n, ClozelRealPlace.IsRegular (σ.twistedNorm δ) →
    (IsElliptic (σ.twistedNorm δ) ↔
      ∃ x : ComplexGroup n, twistedConj σ.inverseUnits x δ ∈ (compactInvolution n).unitary) ∧
    ∀ (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n)),
      R.maximalCompact = (compactInvolution n).unitary →
    ∀ B : R.CasimirForm, ¬ IsElliptic (σ.twistedNorm δ) →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ (r : ℝ), |r| < ε →
        ∀ (f : ComplexGroup n → ℂ), tsupport f ⊆ R.cartanTube B r →
        ∀ [MeasurableSpace (LeftQuotient (twistedCentralizer σ.inverseUnits δ))]
          (ν : Measure (LeftQuotient (twistedCentralizer σ.inverseUnits δ))),
          twistedOrbitalIntegral σ.inverseUnits δ ν f = 0

end Langlands.RealReductive
