import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

namespace Langlands.RealReductive.Bridge
open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.Archimedean Langlands.TraceFormula
  MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ClozelRealPlace.complexGroup_borelSpace
  ClozelRealPlace.quotientMeasurableSpace ClozelRealPlace.quotient_borelSpace

set_option autoImplicit false

def ClozelComplexTestStatement (n : ℕ) : Prop :=
  1 ≤ n →
  ∀ p : ℕ, p ≤ n → (p = n ∨ p = n - 1) →
  ∀ σ : AlgebraInvolution ℝ (MatrixAlgebra n),
    (∀ X : MatrixAlgebra n, σ X () = signatureMatrix n p * star (X ()) * signatureMatrix n p) →
  ∀ κ : Fin n → ℤ, StrictAnti κ →
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (ξK : Representation ℂ σ.unitary W)
    (ξ : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ W),
    FiniteDimensional ℂ W → IsIrreducibleLieRepresentation ξ →
    IsHarrisUnitaryHighestWeight ξ (fun _ => κ) → IsUnitaryDifferential σ ξK ξ →
  ∀ μG : Measure (ComplexGroup n), μG.IsHaarMeasure →
  ∃ φ : ComplexGroup n → ℂ,
    ClozelRealPlace.IsTestFunction (fun g : ComplexGroup n => (g : MatrixAlgebra n)) φ ∧
    ClozelRealPlace.IsBiFinite (compactInvolution n).unitary φ ∧
    HasTwistedTracesOfWeight σ μG (baseChangeWeight κ) φ ∧
    ∀ (μU : Measure σ.unitary), μU.IsHaarMeasure →
    ∀ fEP : σ.unitary → ℂ, Continuous fEP → HasCompactSupport fEP →
      (∀ γ : σ.unitary, ClozelRealPlace.IsRegular (γ : ComplexGroup n) →
        ¬ ClozelRealPlace.IsElliptic (γ : ComplexGroup n) →
        ∀ (c : ℝ) (O : ClozelRealPlace.OrbitMeasures μU (twistedCentralizer (MonoidHom.id σ.unitary) γ)
          (fun u => ((u : ComplexGroup n) : MatrixAlgebra n))
          (ClozelRealPlace.unitaryCentralizerLie σ ((γ : ComplexGroup n) : MatrixAlgebra n)) c),
        orbitalIntegral γ O.quotient fEP = 0) →
      (∀ γ : σ.unitary, ClozelRealPlace.IsRegular (γ : ComplexGroup n) →
        ClozelRealPlace.IsElliptic (γ : ComplexGroup n) →
        ∀ (c : ℝ) (O : ClozelRealPlace.OrbitMeasures μU (twistedCentralizer (MonoidHom.id σ.unitary) γ)
          (fun u => ((u : ComplexGroup n) : MatrixAlgebra n))
          (ClozelRealPlace.unitaryCentralizerLie σ ((γ : ComplexGroup n) : MatrixAlgebra n)) c),
        ((O.centralizer Set.univ).toReal : ℂ) * orbitalIntegral γ O.quotient fEP =
          LinearMap.trace ℂ W (ξK γ)) →
      let f : σ.unitary → ℂ := fun u => (-1 : ℂ) ^ (p * (n - p)) / (n.choose p : ℂ) * fEP u
      ClozelRealPlace.IsAssociated σ μG μU φ f ∧ HasEllipticTwistedOrbitalIntegrals σ μG φ

end Langlands.RealReductive.Bridge
