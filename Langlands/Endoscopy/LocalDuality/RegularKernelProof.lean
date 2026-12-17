import Langlands.Endoscopy.LocalDuality.RegularKernel
import Langlands.GroupScheme.ZExtensionExistenceProof
import Langlands.GroupScheme.Torus.PermutationEmbedding

/-! # Z-extensions with regular kernel characters over prescribed splitting fields -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.AlgebraicGeometry GroupScheme
open GroupScheme.GaloisLatticeRealization GroupScheme.InducedEmbedding

universe u

/-- The character basis of the permutation torus is a union of free Galois orbits. -/
theorem permTorus_hasRegularBasis (F E : Type u) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] (I : Type u) [Fintype I] [DecidableEq I] :
    HasRegularBasis F E (permTorus F E I) := by
  classical
  let e : ((⊤ : IntermediateField F E) →ₐ[F] E) ≃ (E ≃ₐ[F] E) :=
    (AlgEquiv.arrowCongr IntermediateField.topEquiv AlgEquiv.refl).trans
      (algEquivEquivAlgHom F E).symm.toEquiv
  let c : Coord F E I ≃ (E ≃ₐ[F] E) × I :=
    (Equiv.sigmaEquivProdOfEquiv (fun _ : I => e)).trans (Equiv.prodComm _ _)
  let χ := WeilGm.productEmbeddingCharacterEquiv F E (topFamily F E I)
  let b := (Pi.basisFun ℤ (Coord F E I)).map χ.symm.toIntLinearEquiv
  refine ⟨permTorus_isSplit F E I, I, inferInstance, b.reindex c, ?_⟩
  intro σ τ i
  have h : actCoord σ (c.symm (τ, i)) = c.symm (σ * τ, i) := by
    apply c.injective
    have hact (x : Coord F E I) : c (actCoord σ x) = (σ * (c x).1, (c x).2) :=
      Prod.ext (gal_comp F E σ x.2) rfl
    rw [hact, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [b, Module.Basis.reindex_apply, Module.Basis.map_apply, Pi.basisFun_apply]
  exact (permTorus_equiv_symm_galois F E I σ _).trans
    (congrArg χ.symm ((permRep_single σ _).trans (by rw [h])))

/-- The auxiliary torus is chosen on the central cover before the splitting field. -/
theorem regularZExtension : RegularZExtensionStatement.{u} := by
  intro F _ G hG
  obtain ⟨T, hT, h⟩ := exists_auxiliaryTorus_for_zExtension G hG
  refine ⟨T, hT, ?_⟩
  intro E _ _ _ _ hsplit
  obtain ⟨I, _, _, φ, hφ⟩ := IsSplitTorus.exists_mono_permTorus (T := T) hsplit
  obtain ⟨z, hz⟩ := h _ φ (permTorus_isInduced I) hφ
  refine ⟨z, ?_⟩
  rw [hz]
  exact permTorus_hasRegularBasis F E I

end Langlands.Endoscopy.LocalDuality
