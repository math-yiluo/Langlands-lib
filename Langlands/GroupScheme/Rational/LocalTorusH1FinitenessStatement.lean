import Langlands.GroupScheme.GaloisCocycleFiniteRecovery
import Langlands.GroupScheme.Torus.Maximal
import Mathlib.NumberTheory.LocalField.Basic

/-! # Finite families of Galois cocycles for local tori -/

open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

open GaloisPointComparison

universe u

/-- A crossed homomorphism trivial on the fixing subgroup of a finite extension.
For a Galois extension this expresses continuity for discrete coefficients. -/
def IsFiniteGaloisCocycle (F K : Type u) [Field F] [Field K] [Algebra F K]
    (T : GroupScheme (Spec (CommRingCat.of F)))
    (c : (K ≃ₐ[F] K) → rationalPoints (baseChanged F K T)) : Prop :=
  (∀ σ τ, c (σ * τ) = c σ * rationalConjugate F K T σ (c τ)) ∧
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∀ σ ∈ E.fixingSubgroup, c σ = 1

/-- A finite family of continuous cocycles meeting every cohomology class,
with pointwise comparison by a single change of trivialization. -/
def HasFiniteGaloisH1 (F K : Type u) [Field F] [Field K] [Algebra F K]
    (T : GroupScheme (Spec (CommRingCat.of F))) : Prop :=
  ∃ (n : ℕ) (r : Fin n → (K ≃ₐ[F] K) → rationalPoints (baseChanged F K T)),
    (∀ i, IsFiniteGaloisCocycle F K T (r i)) ∧
      ∀ c, IsFiniteGaloisCocycle F K T c →
        ∃ (i : Fin n) (t : rationalPoints (baseChanged F K T)),
          ∀ σ, c σ = t⁻¹ * r i σ * rationalConjugate F K T σ t

/-- The first Galois cohomology of any torus over a characteristic-zero
nonarchimedean local field is finite. -/
def LocalTorusH1FinitenessStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (K : Type u) [Field K] [Algebra F K] [IsAlgClosure F K]
    (T : GroupScheme (Spec (CommRingCat.of F))),
    IsTorus T → HasFiniteGaloisH1 F K T

end Langlands.GroupScheme
