import Langlands.Algebra.HarishChandra.BorelIndependence
import Langlands.Algebra.HarishChandra.ChevalleyRestrictionStatement

/-! # The shifted Harish-Chandra isomorphism -/

set_option autoImplicit false

noncomputable section

universe u v

namespace Langlands.Algebra.HarishChandra

/-- The polynomials on the Cartan dual fixed by the root reflections. -/
def reflectionInvariantSubalgebra {k : Type u} [Field k]
    {L : Type v} [LieRing L] [LieAlgebra k L] (H : LieSubalgebra k L) :
    Subalgebra k (SymmetricAlgebra k H) where
  carrier := {q | ∀ (s : rootReflectionGroup H) (Λ : H →ₗ[k] k),
    SymmetricAlgebra.lift (s.1 Λ) q = SymmetricAlgebra.lift Λ q}
  add_mem' hp hq s Λ := by rw [map_add, map_add, hp s Λ, hq s Λ]
  mul_mem' hp hq s Λ := by rw [map_mul, map_mul, hp s Λ, hq s Λ]
  algebraMap_mem' c s Λ := by simp

/-- The Harish-Chandra homomorphism identifies the enveloping center with the
Weyl-invariant polynomials. With the Verma right-ideal convention, evaluating
at `Λ` gives the scalar at the Verma weight `Λ + ρ`. -/
def HarishChandraIsomorphismStatement : Prop :=
  ∀ (L : Type v) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L), IsSplitCartan H →
      ∃ hc : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) ≃ₐ[ℂ]
          reflectionInvariantSubalgebra H,
        ∀ (B : WeightBasis H) (X : H), IsRealRegular H X →
          ∀ (Λ : H →ₗ[ℂ] ℂ) (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)),
            (z : UniversalEnvelopingAlgebra ℂ L) -
                algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L)
                  (SymmetricAlgebra.lift Λ (hc z : SymmetricAlgebra ℂ H)) ∈
              vermaIdeal H X (Λ + B.rho X)

end Langlands.Algebra.HarishChandra
