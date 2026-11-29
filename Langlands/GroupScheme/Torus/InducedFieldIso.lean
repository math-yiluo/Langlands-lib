import Langlands.GroupScheme.Torus.LatticeGaloisScalarExtension
import Langlands.GroupScheme.Torus.InducedPermutationBasis
import Langlands.GroupScheme.Torus.SplittingDescentHelpers

/-! # Induced tori under isomorphisms of the ground field -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- Base change along a ground-field extension of degree one preserves induced tori.
The splitting field of the original torus, with the transported algebra structure,
splits the base change, and its permuted character basis is carried over by the
tower identification of the character lattices. -/
theorem IsInducedTorus.baseChange_of_bijective {k K : Type u} [Field k] [Field K]
    [Algebra k K] (h : Function.Bijective (algebraMap k K))
    {S : CommGroupScheme (Spec (CommRingCat.of k))} (hS : IsInducedTorus S) :
    IsInducedTorus ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj S) := by
  obtain ⟨E, hEF, hEA, hEfin, hEgal, hE, I, b, hb⟩ := hS
  let := hEF
  let := hEA
  have := hEfin
  have := hEgal
  let e : k ≃+* K := RingEquiv.ofBijective (algebraMap k K) h
  let : Algebra K E := ((algebraMap k E).comp e.symm.toRingHom).toAlgebra
  have : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap k E x = algebraMap k E (e.symm (e x))
    rw [e.symm_apply_apply]
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite k K E
  have : IsGalois K E := IsGalois.tower_top_of_isGalois k K E
  have hc : algebraBaseMap K E ≫ algebraBaseMap k K = algebraBaseMap k E := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq k K E]
  let q := characterLattice.scalarExtensionGaloisEquiv hc S
  exact isInducedTorus_of_equivariant_basis _ E
    ((IsSplitTorus.baseChange_fieldTower_iff k K E S.toGrp).mp hE)
    ((characterLattice.galoisRepresentation k E S).comp (AlgEquiv.restrictScalarsHom k)) b
    q.toLinearEquiv (fun σ x => characterLattice.galoisRepresentation_scalarExtension hc S σ x)
    (fun σ i => hb _ i)

/-- Base change along an isomorphism of ground fields preserves induced tori. -/
theorem IsInducedTorus.baseChange_fieldIso {k K : Type u} [Field k] [Field K]
    (e : k ≃+* K) {S : CommGroupScheme (Spec (CommRingCat.of k))} (hS : IsInducedTorus S) :
    IsInducedTorus ((CommGroupScheme.baseChange
      (Spec.map (CommRingCat.ofHom e.toRingHom))).obj S) := by
  let : Algebra k K := e.toRingHom.toAlgebra
  exact IsInducedTorus.baseChange_of_bijective e.bijective hS

end Langlands.GroupScheme
