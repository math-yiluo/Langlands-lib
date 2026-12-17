import Langlands.GroupScheme.Torus.InducedEmbedding

/-! # Embedding a torus over a prescribed splitting field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme

open GaloisLatticeRealization in
/-- Over a prescribed finite Galois splitting field, the ambient torus can be taken
to be a product of copies of the restriction of scalars of the multiplicative group. -/
theorem IsSplitTorus.exists_mono_permTorus {k E : Type u} [Field k] [Field E] [Algebra k E]
    [FiniteDimensional k E] [IsGalois k E] {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (hsplit : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k E)).obj T).toGrp) :
    ∃ (J : Type u) (_ : Fintype J) (_ : DecidableEq J) (φ : T ⟶ permTorus k E J),
      Mono (CommGroupScheme.groupHom φ).hom.hom := by
  classical
  let bc := CommGroupScheme.baseChange (algebraBaseMap k E)
  have hTE : IsSplitTorus (bc.obj T).toGrp := hsplit
  obtain ⟨J, _, ⟨eT⟩⟩ := hTE
  let : Fintype J := Fintype.ofFinite J
  let cT : characterLattice (bc.obj T) ≃+ (J → ℤ) :=
    (characterLattice.congr (CommGroupScheme.isoOfGroupIso
      (U := splitTorus.commGroupScheme (Spec (CommRingCat.of E)) J) eT)).trans
      (splitTorus.characterLatticeEquiv E J)
  let b : Module.Basis J ℤ (characterLattice (bc.obj T)) :=
    (Pi.basisFun ℤ J).map cT.symm.toIntLinearEquiv
  let ρ := characterLattice.galoisRepresentation k E T
  let R := permTorus k E J
  have hR : IsSplitTorus (bc.obj R).toGrp := permTorus_isSplit k E J
  let eR := WeilGm.productEmbeddingCharacterEquiv k E (topFamily k E J)
  let F : characterLattice (bc.obj R) →+ characterLattice (bc.obj T) :=
    (sumMap ρ b).toAddMonoidHom.comp eR.toAddMonoidHom
  have hF : ∀ (σ : E ≃ₐ[k] E) (χ : characterLattice (bc.obj R)),
      F (characterLattice.galoisRepresentation k E R σ χ) =
        characterLattice.galoisRepresentation k E T σ (F χ) := by
    intro σ χ
    change sumMap ρ b (eR (characterLattice.galoisRepresentation k E R σ χ)) =
      ρ σ (sumMap ρ b (eR χ))
    rw [permTorus_equiv_galois k E J σ χ, sumMap_permRep]
  have hFs : Function.Surjective F := by
    intro χ
    obtain ⟨m, rfl⟩ := sumMap_surjective_of_basis ρ b χ
    refine ⟨eR.symm m, ?_⟩
    change sumMap ρ b (eR (eR.symm m)) = sumMap ρ b m
    rw [AddEquiv.apply_symm_apply]
  obtain ⟨φ, hφ, -⟩ := hR.existsUnique_hom_of_equivariant_characterMap F hF
  refine ⟨J, inferInstance, inferInstance, φ, ⟨fun {U} x y h => ?_⟩⟩
  let := GaloisCocharacterDescent.faithful_algebraPullback k E
  let P := Over.pullback (algebraBaseMap k E)
  apply P.map_injective
  apply IsSplitTorus.point_ext_characters (T := bc.obj T) hsplit
  intro χ
  obtain ⟨χ', rfl⟩ := hFs χ
  rw [← hφ χ']
  change P.map x ≫ P.map (CommGroupScheme.groupHom φ).hom.hom ≫
      (CommGroupScheme.groupHom χ').hom.hom =
    P.map y ≫ P.map (CommGroupScheme.groupHom φ).hom.hom ≫
      (CommGroupScheme.groupHom χ').hom.hom
  rw [← Functor.map_comp_assoc, h, Functor.map_comp_assoc]

end Langlands.GroupScheme
