import Langlands.Endoscopy.Tempered.StableExponentialStatement
import Langlands.Endoscopy.Weighted.CommutingLattice

/-! # Uniform chart coverage for regular stable classes near zero -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel ChartRows Filter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped _root_.Topology

universe u

/-- Lower characteristic coefficients control representatives near zero.
Consequently all regular rational orbits in a sufficiently small stable class
meet a prescribed neighborhood, also after exponentiation. -/
def SmallStableStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    (∀ {n : ℕ} (ρ : MatrixRepresentation G (Fin n)), Function.Injective (ρ.kernelDifferential F) →
      ∀ U ∈ 𝓝 (0 : Space G), ∀ᶠ c in 𝓝 (0 : Fin n → F),
        ∀ x, Regular G x → (∀ k : Fin n, tangentCoefficients ρ x k = c k) →
          ∃ r : rationalPoints G, r⁻¹ • x ∈ U) ∧
    (∀ U ∈ 𝓝 (0 : Space G), ∀ᶠ x in 𝓝 (0 : Space G),
      ∀ (K : Type u) [Field K] [Algebra F K], ∀ y ∈ stable G K x, Regular G y →
        ∃ r : rationalPoints G, r⁻¹ • y ∈ U) ∧
    ∀ e : OpenPartialHomeomorph (Space G) (rationalPoints G),
      0 ∈ e.source → (∀ x ∈ e.source, IsLieExponential G x (e x)) →
      ∀ᶠ x in 𝓝 (0 : Space G), (∀ y ∈ stable G (SeparableClosure F) x, Regular G y) →
        ∀ h ∈ groupClass G (e x), ∃ r : rationalPoints G, r⁻¹ * h * r ∈ e.target

end Langlands.Endoscopy.Tempered
