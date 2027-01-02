import Langlands.Endoscopy.Tempered.KernelGermCoefficientsStatement
import Langlands.Endoscopy.Tempered.ClassicalCoordinatesStatement
import Langlands.Endoscopy.Tempered.RationalChartStatement
import Langlands.Endoscopy.Tempered.SplitRegularFiltrationStatement
import Langlands.HarmonicAnalysis.CharacterTransport

/-! # Kernel coefficients and explicit Whittaker characters in types B and C -/

namespace Langlands.Endoscopy
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Tempered LieKernel HarmonicAnalysis Generic
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped _root_.Matrix _root_.Matrix.Norms.Elementwise

universe i v o k

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 120000

namespace SplitBC

/-- A similitude sends the nilpotent to a torus conjugate of the sum of
negative simple vectors. Its conjugation pulls back the pinned character. -/
def WhittakerAt {F : Type} [NontriviallyNormedField F] (a : Family) (n : ℕ)
    (ψ : UnitaryAdditiveCharacter F) (y : lieSpace a n F)
    (V : Subgroup (points a n F)) (ξ : V →* ℂˣ) : Prop :=
  let H := points a n F
  ∃ (P : (Mat a n F)ˣ) (r : Fˣ) (φ : H ≃ₜ* H) (t : H),
    P.valᵀ * gram a n F * P.val = (r : F) • gram a n F ∧
    t ∈ torus a n F ∧ P.val * y.val * (P⁻¹).val =
      t.val.val * (∑ j : Fin n, negativeSimple a F j) * (t.val⁻¹).val ∧
    (∀ g, (φ g).val = P * g.val * P⁻¹) ∧ V = (unipotent a n F).comap φ.toMonoidHom ∧
    ∀ (g : V) (h : unipotent a n F), φ g = h → ξ g = whittaker a n ψ.complex h

end SplitBC

/-- Matrix coordinates and all trace multiples together with the
character and kernel conclusions for the prescribed relation `W`. -/
def Tempered.ClassicalKernelCoefficients {F Idx : Type} [NontriviallyNormedField F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F] [CompleteSpace F] [CharZero F]
    [Fintype Idx] [DecidableEq Idx] (K : Type) [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} (ρ : MatrixRepresentation G Idx)
    (H : Subgroup (Matrix Idx Idx F)ˣ) (Z : Submodule F (Matrix Idx Idx F))
    [MulAction H Z] (R : Z → Prop) (dim : ℕ) (β₀ : LinearMap.BilinForm F Z)
    (W : UnitaryAdditiveCharacter F → Fˣ → Z → (V : Subgroup H) → (V →* ℂˣ) → Prop) : Prop :=
    ∃ (_ha : IsAffineHom G.X.hom) (_ht : LocallyOfFiniteType G.X.hom),
      ∃ (b : rationalPoints G ≃ₜ* H) (L : Space G ≃L[F] Z),
        (∀ g, (b g).val = ρ.rationalMatrix g) ∧
        (∀ y, (L y).val = ρ.tangentMatrix F y.toMul) ∧
        (∀ g : rationalPoints G, ∀ y, L (g • y) = b g • L y) ∧
        (∃ u : OpenPartialHomeomorph (Space G) (rationalPoints G),
          0 ∈ u.source ∧ u 0 = 1 ∧ (∀ y ∈ u.source, IsLieExponential G y (u y)) ∧
          ConjugacyChart u) ∧
        ∀ c : Fˣ, ∃ B : Pairing G,
          (∀ y z, B.form y z = (c : F) * β₀ (L y) (L z)) ∧
          ∀ (u : OpenPartialHomeomorph (Space G) (rationalPoints G))
            (ψ : UnitaryAdditiveCharacter F),
            0 ∈ u.source → (∀ y ∈ u.source, IsLieExponential G y (u y)) →
            KernelGermCoefficients.{i,v,o,k} K b L ψ R dim B ((c : F) • β₀) u (W ψ c)

namespace SplitBC

/-- All nonzero multiples of the trace pairing and arbitrary rational
exponential charts, with the same additive character in the kernel and
the rescaled character in the standard Whittaker coordinates. -/
def SplitKernelCoefficientsStatement : Prop :=
  ∀ {F K : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CompleteSpace F] [IsUltrametricDist F] [CharZero F] [Field K] [Algebra F K]
    [IsAlgClosure F K] (a : Family) (n : ℕ),
    letI := adjointAction a n F
    ClassicalKernelCoefficients.{i,v,o,k} K
      (FormIsometry.inclusion (R := CommRingCat.of F) (gram a n F) (a = .oddSO))
      (points a n F) (lieSpace a n F) (fun y => ∀ l : ℕ, y.val ^ l = 0 ↔ size a n ≤ l)
      (2*n^2) (lieTrace a n F) (fun ψ c => WhittakerAt a n (ψ.scale c))

end SplitBC
end Langlands.Endoscopy
