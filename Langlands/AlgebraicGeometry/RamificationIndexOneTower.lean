import Langlands.AlgebraicGeometry.DvrSmootheningStatement
import StacksFrontier.RingTheory.GeometricallyReduced.TensorProduct

/-! # Ramification index one in towers of local rings -/

noncomputable section

universe u

open IsLocalRing
open scoped TensorProduct

namespace Langlands.AlgebraicGeometry

/-- In a tower of fields `k ⊆ E` with an `E`-algebra `F`, if `E` is separable algebraic over
`k` and `F` is geometrically reduced over `E`, then `F` is geometrically reduced over `k`. -/
theorem isGeometricallyReduced_of_isSeparable_of_isGeometricallyReduced
    (k E F : Type*) [Field k] [Field E] [CommRing F] [Algebra k E] [Algebra E F] [Algebra k F]
    [IsScalarTower k E F] [Algebra.IsSeparable k E] [Algebra.IsGeometricallyReduced E F] :
    Algebra.IsGeometricallyReduced k F := by
  rw [Algebra.isGeometricallyReduced_field_iff]
  have : Algebra.IsGeometricallyReduced k E := .of_isSeparable k E
  have h₁ : IsReduced (E ⊗[k] AlgebraicClosure k) :=
    isReduced_of_injective (Algebra.TensorProduct.comm k E (AlgebraicClosure k))
      (Algebra.TensorProduct.comm k E (AlgebraicClosure k)).injective
  have h₂ : IsReduced (F ⊗[E] (E ⊗[k] AlgebraicClosure k)) :=
    isReduced_of_injective (Algebra.TensorProduct.comm E F (E ⊗[k] AlgebraicClosure k))
      (Algebra.TensorProduct.comm E F (E ⊗[k] AlgebraicClosure k)).injective
  have h₃ : IsReduced (F ⊗[k] AlgebraicClosure k) :=
    isReduced_of_injective (Algebra.TensorProduct.cancelBaseChange k E F F (AlgebraicClosure k)).symm
      (Algebra.TensorProduct.cancelBaseChange k E F F (AlgebraicClosure k)).symm.injective
  exact isReduced_of_injective (Algebra.TensorProduct.comm k (AlgebraicClosure k) F)
    (Algebra.TensorProduct.comm k (AlgebraicClosure k) F).injective

/-- Let `R → S → T` be local homomorphisms. If `𝔪_R` generates `𝔪_S`, the residue field
of `S` is separable over that of `R`, and `S → T` has ramification index one, then
`R → T` has ramification index one. -/
theorem isRamificationIndexOne_of_isScalarTower
    (R S T : Type u) [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S] [CommRing T]
    [IsLocalRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [IsLocalHom (algebraMap R S)] [IsLocalHom (algebraMap S T)] [IsLocalHom (algebraMap R T)]
    (hmax : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S)
    (hsep : Algebra.IsSeparable (ResidueField R) (ResidueField S))
    (h : IsRamificationIndexOne S T) : IsRamificationIndexOne R T := by
  obtain ⟨hmax', hred⟩ := h
  refine ⟨?_, ?_⟩
  · rw [IsScalarTower.algebraMap_eq R S T, ← Ideal.map_map, hmax, hmax']
  · exact isGeometricallyReduced_of_isSeparable_of_isGeometricallyReduced
      (ResidueField R) (ResidueField S) (ResidueField T)

end Langlands.AlgebraicGeometry
