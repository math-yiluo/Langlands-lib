import Langlands.Correspondence.Laumon.IntegralMonodromyMatrices
import WeilConjectures.NumberTheory.Padics.IntegersModPow
import WeilConjectures.NumberTheory.Padics.IntegersResidueField

/-!
# Prescribed integral matrices of a continuous representation

An integral matrix presentation of a representation gives an action on the
specified free lattice and has continuous reductions. A ring map from the
ring of integers to a finite field factors through the residue field.
-/

noncomputable section

universe u v w

open PadicAlgCl Module

namespace Langlands.Henniart.Laumon

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Every ring map from the integers of a finite subextension of `ℚ̄_ℓ` to a
finite field has kernel the maximal ideal. -/
theorem ker_integersToFiniteField
    (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] E]
    {Λ : Type v} [Field Λ] [Finite Λ] (φ : integers ℓ E →+* Λ) :
    RingHom.ker φ = IsLocalRing.maximalIdeal _ := by
  have hchar := CharP.char_ne_zero_of_finite Λ (ringChar Λ)
  have hp : (ringChar Λ : integers ℓ E) ∈ RingHom.ker φ := RingHom.mem_ker.mpr (by
    rw [map_natCast, CharP.cast_eq_zero])
  have hker : RingHom.ker φ ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hp
    exact Nat.cast_ne_zero.mpr hchar hp
  exact IsLocalRing.eq_maximalIdeal ((RingHom.ker_isPrime φ).isMaximal hker)

/-- A finite field receiving a ring map from `𝒪_E` has characteristic `ℓ`. -/
theorem charP_integersToFiniteField
    (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] E]
    {Λ : Type v} [Field Λ] [Finite Λ] (φ : integers ℓ E →+* Λ) : CharP Λ ℓ := by
  have hℓ : (ℓ : integers ℓ E) ∈ RingHom.ker φ := by
    rw [ker_integersToFiniteField ℓ E φ]
    exact natCast_mem_maximalIdeal_integers ℓ E
  apply (CharP.charP_iff_prime_eq_zero (R := Λ) (Fact.out : ℓ.Prime)).2
  simpa only [map_natCast] using RingHom.mem_ker.mp hℓ

namespace IntegralMatrices

variable {G : Type w} [Group G] {V : Type v}
  [AddCommGroup V] [Module (PadicAlgCl ℓ) V] {n : ℕ}
  (ρ : Representation (PadicAlgCl ℓ) G V) (b : Module.Basis (Fin n) (PadicAlgCl ℓ) V)
  (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
  (A : G → Matrix (Fin n) (Fin n) (integers ℓ E))
  (hA : ∀ g, LinearMap.toMatrix b b (ρ g) = (A g).map (integersMap ℓ E))

/-- Integral matrices in a prescribed basis inherit the multiplicative identities of the
given representation. -/
def monoidHomOfPrescribedMatrices : G →* Matrix (Fin n) (Fin n) (integers ℓ E) where
  toFun := A
  map_one' := Matrix.map_injective (integersMap_injective ℓ E) (by
    change (A 1).map (integersMap ℓ E) =
      (1 : Matrix (Fin n) (Fin n) (integers ℓ E)).map (integersMap ℓ E)
    rw [← hA, map_one, LinearMap.toMatrix_one, Matrix.map_one _ (map_zero _) (map_one _)])
  map_mul' g h := Matrix.map_injective (integersMap_injective ℓ E) (by
    change (A (g * h)).map (integersMap ℓ E) = (A g * A h).map (integersMap ℓ E)
    rw [← hA, Matrix.map_mul, ← hA, ← hA, map_mul, LinearMap.toMatrix_mul])

variable [TopologicalSpace G]

include hA in
/-- The entries of the prescribed matrices are continuous for the subspace topology
on the ring of integers. -/
theorem continuous_prescribedMatrixEntry
    (hρ : ∀ (φ : Module.Dual (PadicAlgCl ℓ) V) (v : V), Continuous fun g ↦ φ (ρ g v))
    (i j : Fin n) :
    letI := normedFieldOfAlgebra ℓ E
    Continuous fun g ↦ A g i j := by
  have hQ : Continuous fun g ↦ integersMap ℓ E (A g i j) := by
    refine (hρ (b.coord i) (b j)).congr fun g ↦ ?_
    rw [← Matrix.map_apply (f := integersMap ℓ E), ← hA, LinearMap.toMatrix_apply,
      Module.Basis.coord_apply]
  exact continuous_induced_rng.2 (continuous_induced_rng.2 hQ)

include hA in
/-- The entrywise reduction of the prescribed matrices modulo `ℓ^m` is continuous. -/
theorem continuous_prescribedMatrixModPow
    (hρ : ∀ (φ : Module.Dual (PadicAlgCl ℓ) V) (v : V), Continuous fun g ↦ φ (ρ g v))
    (m : ℕ) :
    Continuous fun g ↦ (A g).map (integersModPowMk ℓ E m) := by
  let := normedFieldOfAlgebra ℓ E
  exact continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_integersModPowMk ℓ E m).comp (continuous_prescribedMatrixEntry ℓ ρ b E A hA hρ i j)

include hA in
/-- The entrywise reduction of the prescribed matrices to the residue field is continuous. -/
theorem continuous_prescribedMatrixResidue
    (hρ : ∀ (φ : Module.Dual (PadicAlgCl ℓ) V) (v : V), Continuous fun g ↦ φ (ρ g v)) :
    Continuous fun g ↦ (A g).map (integersResidue ℓ E) := by
  let := normedFieldOfAlgebra ℓ E
  exact continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_integersResidue ℓ E).comp (continuous_prescribedMatrixEntry ℓ ρ b E A hA hρ i j)

/-- A continuous matrix action with discrete coefficients has open kernel. -/
theorem isOpen_ker_of_continuous_matrixHom
    {R : Type u} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
    (α : G →* Matrix (Fin n) (Fin n) R) (hα : Continuous α) : IsOpen (α.ker : Set G) :=
  (isOpen_discrete ({1} : Set (Matrix (Fin n) (Fin n) R))).preimage hα

end IntegralMatrices

end Langlands.Henniart.Laumon
