import Langlands.GroupScheme.Torus.WeilBasisCoordinates
import Langlands.GroupScheme.Torus.FiniteGaloisCharacterDescent
import Langlands.Algebra.FiniteGaloisOrbits
import Langlands.Algebra.PermutationBasisCoordinates

/-! # Embedding coordinates for a permuted character basis -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.PermutationBasis

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem coordinate_character (k L : Type u) [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] [IsGalois k L] {n : ℕ}
    (E : ULift.{u} (Fin n) → IntermediateField k L)
    {I : Type u} (e : (Σ i, E i →ₐ[k] L) ≃ I)
    (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (b : Module.Basis I ℤ (characterLattice ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj T)))
    (a : T ≅ WeilGm.commGroupScheme (CommRingCat.of k) (∀ i, E i))
    (ha : ∀ χ, (CommGroupScheme.baseChange (algebraBaseMap k L)).map a.hom ≫ χ =
      coordinateEquiv b e (WeilGm.productEmbeddingCharacterEquiv k L E χ))
    (Y : Over (Spec (CommRingCat.of L)))
    (x : Y ⟶ ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj T).X)
    (j : Σ i, E i →ₐ[k] L) :
    Gm.pointsEquiv _ Y (x ≫ (CommGroupScheme.groupHom (b (e j))).hom.hom) =
      WeilGm.productEmbeddingPointsEquiv k L E Y
        (x ≫ (CommGroupScheme.groupHom
          ((CommGroupScheme.baseChange (algebraBaseMap k L)).map a.hom)).hom.hom) j := by
  classical
  let m : (Σ i, E i →ₐ[k] L) → ℤ := fun l => if l = j then 1 else 0
  have hm : coordinateEquiv b e m = b (e j) := by
    rw [coordinateEquiv_apply]
    simp [m, ite_smul]
  have hc := ha ((WeilGm.productEmbeddingCharacterEquiv k L E).symm m)
  rw [AddEquiv.apply_symm_apply, hm] at hc
  rw [← hc, comp_groupHom_comp, WeilGm.productEmbeddingCharacterEquiv_symm_points]
  simp [m, apply_ite]

/-- Descend the embedding presentation with its given basis and compute the
pullback of each coordinate on arbitrary points over the splitting field. -/
theorem weilBasisCoordinates : WeilBasisCoordinatesStatement.{u} := by
  classical
  intro k L _ _ _ _ _ T I _ b hL hb
  let ρ := characterLattice.galoisRepresentation k L T
  let : MulAction (L ≃ₐ[k] L) I := MulAction.compHom I (indexAction ρ b hb)
  obtain ⟨n, E, e, he⟩ :=
    Langlands.Algebra.FiniteGaloisOrbits.exists_finite_fields k L (I := I)
  let q : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
  let E' : ULift.{u} (Fin n) → IntermediateField k L := fun i => E (q i)
  let e' : (Σ i, E' i →ₐ[k] L) ≃ I :=
    (Equiv.sigmaCongrLeft (β := fun i => E i →ₐ[k] L) q).trans e
  let c := coordinateEquiv b e'
  let f := (WeilGm.productEmbeddingCharacterEquiv k L E').trans c.toAddEquiv
  have hf (σ : L ≃ₐ[k] L)
      (χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj
        (WeilGm.commGroupScheme (CommRingCat.of k) (∀ i, E' i)))) :
      f (characterLattice.galoisRepresentation k L
          (WeilGm.commGroupScheme (CommRingCat.of k) (∀ i, E' i)) σ χ) =
        characterLattice.galoisRepresentation k L T σ (f χ) := by
    change c (WeilGm.productEmbeddingCharacterEquiv k L E'
      (characterLattice.galoisRepresentation k L
        (WeilGm.commGroupScheme (CommRingCat.of k) (∀ i, E' i)) σ χ)) =
      ρ σ (c (WeilGm.productEmbeddingCharacterEquiv k L E' χ))
    rw [WeilGm.productEmbeddingCharacterEquiv_galoisRepresentation]
    exact coordinateEquiv_equivariant_of_permuted ρ b hb e'
      (WeilGm.productEmbeddingPermutationHom k L E')
      (fun g j => he g (q j.1) j.2) σ
      (WeilGm.productEmbeddingCharacterEquiv k L E' χ)
  have hW : IsSplitTorus
      ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj
        (WeilGm.commGroupScheme (CommRingCat.of k) (∀ i, E' i))).toGrp := by
    exact ⟨(Σ i, E' i →ₐ[k] L), inferInstance,
      ⟨WeilGm.decompositionIso (CommRingCat.of k) (CommRingCat.of L) (∀ i, E' i)
        (Σ i, E' i →ₐ[k] L) (WeilGm.productEmbeddingDecomposition k L E')⟩⟩
  obtain ⟨a, ha⟩ := hL.exists_iso_of_equivariant_characterEquiv hW f hf
  refine ⟨n, E', e', a, ?_, coordinate_character k L E' e' T b a ha⟩
  intro σ j
  exact (apply_basis ρ b hb σ (e' j)).trans (congrArg b (he σ (q j.1) j.2).symm)

end Langlands.GroupScheme
