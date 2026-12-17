import Langlands.Cohomology.Tate.FreeTensorCupProof
import Langlands.Cohomology.Tate.ZeroProof
import Langlands.GaloisCohomology.Local.TateClassProof
import Langlands.GaloisCohomology.Local.FiniteInvariantProof

/-! # Vanishing of `H²(Gal(E/F), E^× ⊗ D)` for a free lattice `D` without invariants -/

open CategoryTheory
open scoped MonoidalCategory
open Langlands.Tate (IntegralScalar)
open Langlands.ClassFieldTheory.Local (unitsRepresentation)

universe u

namespace Langlands.GaloisCohomology.Local

/-- Zeroth Tate cohomology vanishes when the module has no nonzero invariant vector. -/
theorem tateCohomology_zero_subsingleton {G : Type u} [Group G] [Fintype G]
    (D : Rep.{u} IntegralScalar.{u} G) (hD : ∀ x : D, (∀ g, D.ρ g x = x) → x = 0) :
    Subsingleton (tateCohomology D 0) := by
  have hinv : ∀ x : D.ρ.invariants, x = 0 := fun x =>
    Subtype.ext (hD x.1 fun g => x.2 g)
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := Langlands.Tate.zeroClass_surjective D a
  obtain ⟨y, rfl⟩ := Langlands.Tate.zeroClass_surjective D b
  rw [hinv x, hinv y]

/-- For a finite Galois extension `E/F` of nonarchimedean local fields and a representation `D`
of `Gal(E/F)` on a free integral module without nonzero invariants, the second cohomology of
`E^× ⊗ D` vanishes. -/
theorem unitsTensor_h2_subsingleton (F E K : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [Field K] [Algebra F E]
    [Algebra F K] [Algebra E K] [IsScalarTower F E K] [IsSepClosure F K]
    [FiniteDimensional F E] [IsGalois F E] [Fintype (E ≃ₐ[F] E)]
    (D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)) [Module.Free IntegralScalar.{u} D]
    (hD : ∀ x : D, (∀ g, D.ρ g x = x) → x = 0) :
    Subsingleton (groupCohomology (unitsRepresentation F E ⊗ D) 2) := by
  obtain ⟨a, ha, -⟩ := (finiteInvariantStatement F E K).2.2.1
  have hT := localTateClass finiteInvariantStatement F E K a ha
  have hbij := Langlands.Tate.freeTensorCup (E ≃ₐ[F] E) (unitsRepresentation F E) D a hT 0
  have := tateCohomology_zero_subsingleton D hD
  have hsub : Subsingleton (tateCohomology (unitsRepresentation F E ⊗ D)
      (2 + 0)) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨x', rfl⟩ := hbij.2 x
    obtain ⟨y', rfl⟩ := hbij.2 y
    rw [Subsingleton.elim x' y']
  rw [add_zero] at hsub
  refine ⟨fun x y => ?_⟩
  let e := ((TateCohomology.isoGroupCohomology 2).app (unitsRepresentation F E ⊗ D)).toLinearEquiv
  apply e.symm.injective
  exact Subsingleton.elim _ _

end Langlands.GaloisCohomology.Local
