import Langlands.GroupScheme.Torus.WeilRestrictionProductCharacters

/-! # Weil coordinates realizing a specified character basis -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

set_option maxHeartbeats 600000 in
/-- A Galois-permuted character basis gives a Weil presentation in which the
individual embedding coordinates evaluate the specified characters. -/
def WeilBasisCoordinatesStatement : Prop :=
  ∀ (k L : Type u) [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
    (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (I : Type u) [Finite I]
    (b : Module.Basis I ℤ (characterLattice ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj T))),
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj T).toGrp →
    (∀ (σ : L ≃ₐ[k] L) (i : I), ∃ j, characterLattice.galoisRepresentation k L T σ (b i) = b j) →
    ∃ (n : ℕ) (E : ULift.{u} (Fin n) → IntermediateField k L)
      (e : (Σ i, E i →ₐ[k] L) ≃ I) (a : T ≅ WeilGm.commGroupScheme (CommRingCat.of k) (∀ i, E i)),
      (∀ (σ : L ≃ₐ[k] L) (j : Σ i, E i →ₐ[k] L),
        characterLattice.galoisRepresentation k L T σ (b (e j)) =
          b (e ⟨j.1, σ.toAlgHom.comp j.2⟩)) ∧
      ∀ (Y : Over (Spec (CommRingCat.of L)))
        (x : Y ⟶ ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj T).X)
        (j : Σ i, E i →ₐ[k] L),
        Gm.pointsEquiv _ Y (x ≫ (CommGroupScheme.groupHom (b (e j))).hom.hom) =
          WeilGm.productEmbeddingPointsEquiv k L E Y
            (x ≫ (CommGroupScheme.groupHom
              ((CommGroupScheme.baseChange (algebraBaseMap k L)).map a.hom)).hom.hom) j

end Langlands.GroupScheme
