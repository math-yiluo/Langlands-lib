import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.LatticeReductionEulerCharacteristicInputs
import Langlands.Correspondence.Laumon.GenericStalkGaloisAction
import Langlands.AlgebraicGeometry.FiniteEtale.GenericFiberConnected

/-!
# Finite locally constant sheaves are determined by their generic Galois modules

This module proves `FiniteLocallyConstantGenericIsoStatement`: on a nonempty open `U` of an
integral locally noetherian scheme `C` whose local rings at the points of `U` are integrally
closed, two finite locally constant étale sheaves of modules over a finite field `Λ` with
isomorphic generic Galois modules (`torsionGenericMonodromy`) are isomorphic.

* `curveGenericPoint_isPreimmersion` and `genericPoint_mem_range_curveGenericPoint`: the generic
  point `Spec K(C) → U` is a preimmersion whose image contains the generic point of `U`.
* `exists_galoisToFundamentalGroup_smul_eq`: the Galois group `Gal(K^sep/K)` acts transitively,
  through its image in a fundamental group of `U` at the geometric generic point, on the
  geometric generic fibre of every connected finite étale `U`-scheme (the input of SGA 1,
  Exposé V, Proposition 8.2).
* `finiteLocallyConstantGenericIso`: the target statement.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory Limits Opposite

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry Scheme

section Generic

variable (C : Scheme.{u}) [IsIntegral C] (U : C.Opens) [Nonempty U]

/-- The generic point `Spec K(C) → U` of a nonempty open `U` of an integral scheme is a
preimmersion. -/
instance curveGenericPoint_isPreimmersion : IsPreimmersion (curveGenericPoint C U) := by
  have : IsPreimmersion (curveGenericPoint C U ≫ U.ι) := by
    rw [curveGenericPoint, Opens.fromSpecStalkOfMem_ι]
    infer_instance
  exact IsPreimmersion.of_comp _ U.ι

/-- The image of the generic point `Spec K(C) → U` contains the generic point of `U`. -/
lemma genericPoint_mem_range_curveGenericPoint :
    genericPoint U ∈ Set.range (curveGenericPoint C U) := by
  refine ⟨IsLocalRing.closedPoint _, U.ι.isOpenEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, curveGenericPoint, Opens.fromSpecStalkOfMem_ι,
    fromSpecStalk_closedPoint, genericPoint_eq_of_isOpenImmersion]

variable [IsLocallyNoetherian C]

/-- **Transitivity of the generic Galois group on geometric generic fibres.** Let `C` be an
integral locally noetherian scheme and `U` a nonempty open of `C` at whose points the local rings
of `C` are integrally closed. Let `G` be a fundamental group of `U` at the geometric generic
point `s : Spec K(C)^sep → Spec K(C) → U`. Then for every connected finite étale `U`-scheme `P`,
the Galois group `Gal(K(C)^sep/K(C))` acts transitively on the geometric fibre `P_s` through its
image in `G` (`AlgebraicGeometry.Scheme.FiniteEtale.galoisToFundamentalGroup`). -/
lemma exists_galoisToFundamentalGroup_smul_eq
    (hU : ∀ x ∈ U, IsIntegrallyClosed (C.presheaf.stalk x))
    (G : Type u) [Group G] [∀ P, MulAction G ((FiniteEtale.fiber
      (FiniteEtale.pointOfAlgebra (K := C.functionField) (SeparableClosure C.functionField)
        (curveGenericPoint C U))).obj P)]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [PreGaloisCategory.IsFundamentalGroup (FiniteEtale.fiber
      (FiniteEtale.pointOfAlgebra (K := C.functionField) (SeparableClosure C.functionField)
        (curveGenericPoint C U))) G]
    (P : U.toScheme.FiniteEtale) [PreGaloisCategory.IsConnected P]
    (x y : (FiniteEtale.fiber (FiniteEtale.pointOfAlgebra (K := C.functionField)
      (SeparableClosure C.functionField) (curveGenericPoint C U))).obj P) :
    ∃ σ : Gal(SeparableClosure C.functionField/C.functionField),
      FiniteEtale.galoisToFundamentalGroup (K := C.functionField) (curveGenericPoint C U)
        (Iso.refl _) G σ • x = y := by
  have hY : ∀ y : U.toScheme, IsDomain (U.toScheme.presheaf.stalk y) ∧
      IsIntegrallyClosed (U.toScheme.presheaf.stalk y) := fun y ↦ ⟨inferInstance, by
    have := hU y.1 y.2
    exact IsIntegrallyClosed.of_equiv (U.stalkIso y).symm.commRingCatIsoToRingEquiv⟩
  have : PreGaloisCategory.IsConnected ((FiniteEtale.pullback (curveGenericPoint C U)).obj P) :=
    FiniteEtale.isConnected_pullback_of_genericPoint_mem_range hY (curveGenericPoint C U)
      (genericPoint_mem_range_curveGenericPoint C U) P
  obtain ⟨σ, hσ⟩ :=
    FiniteEtale.exists_galoisToAut_eq (K := C.functionField) (curveGenericPoint C U) P x y
  refine ⟨σ, ?_⟩
  have h := FiniteEtale.galoisToFundamentalGroup_smul (K := C.functionField)
    (curveGenericPoint C U) (Iso.refl _) G σ P x
  simp only [Iso.refl_hom, NatTrans.id_app] at h
  erw [h]
  exact hσ

end Generic

/-- **Finite locally constant sheaves are determined by their generic Galois modules** (SGA 1,
Exposé V, §7 and Proposition 8.2). On a nonempty open `U` of an integral locally noetherian
scheme `C` whose local rings at the points of `U` are integrally closed, two finite locally
constant étale sheaves of modules over a finite field `Λ` whose generic Galois modules
`torsionGenericMonodromy Λ U Gᵢ` are isomorphic are isomorphic. -/
theorem finiteLocallyConstantGenericIso : FiniteLocallyConstantGenericIsoStatement.{u} := by
  intro C _ _ U _ hU Λ _ _ G₁ G₂ hG₁ hG₂ ⟨e⟩
  let η : Spec (.of C.functionField) ⟶ U := curveGenericPoint C U
  let s := FiniteEtale.pointOfAlgebra (K := C.functionField) (SeparableClosure C.functionField) η
  obtain ⟨π, _, _⟩ := FiniteEtale.exists_isFundamentalGroup s
  let ρ := FiniteEtale.galoisToFundamentalGroup (K := C.functionField)
    (Ω := SeparableClosure C.functionField) η (Iso.refl _) π
  let ι₁ := galoisFiberUpperStarModuleIso Λ (L := C.functionField)
    (SeparableClosure C.functionField) η G₁
  let ι₂ := galoisFiberUpperStarModuleIso Λ (L := C.functionField)
    (SeparableClosure C.functionField) η G₂
  -- the linear isomorphism of geometric generic stalks given by `e`
  let φ : ((pointSmallEtale s).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj G₁ ≃ₗ[Λ]
      ((pointSmallEtale s).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj G₂ :=
    ι₁.toLinearEquiv.symm.trans
      ((Representation.equivOfIso e).toLinearEquiv.trans ι₂.toLinearEquiv)
  have hφ (x) : φ x = ι₂.hom (e.hom.hom (ι₁.inv x)) := rfl
  -- `φ` commutes with the action of the image of the Galois group
  have hφρ (σ : Gal(SeparableClosure C.functionField/C.functionField)) (x) :
      φ (hG₁.galoisAct s π (ρ σ) x) = hG₂.galoisAct s π (ρ σ) (φ x) := by
    obtain ⟨z, rfl⟩ : ∃ z, ι₁.hom z = x := ⟨ι₁.inv x, Iso.inv_hom_id_apply ι₁ x⟩
    rw [← galoisFiberUpperStarModuleIso_hom_fiberRepresentation Λ (K := C.functionField) η π hG₁ σ
      z, hφ, hφ, Iso.hom_inv_id_apply, Iso.hom_inv_id_apply]
    erw [Rep.hom_comm_apply e.hom σ z]
    exact galoisFiberUpperStarModuleIso_hom_fiberRepresentation Λ (K := C.functionField) η π hG₂ σ
      (e.hom.hom z)
  -- hence with the action of the fundamental group
  have hφπ (g : π) (x) : φ (hG₁.galoisAct s π g x) = hG₂.galoisAct s π g (φ x) :=
    IsFiniteLocallyConstantSheaf.galoisAct_comm_of_isPretransitive s ρ
      (fun P _ x y ↦ exists_galoisToFundamentalGroup_smul_eq C U hU π P x y) hG₁ hG₂ φ hφρ g x
  let R := Scheme.galoisRepFunctor (s := s) (G := π) (Λ := Λ)
  let i : R.obj ⟨G₁, hG₁⟩ ≅ R.obj ⟨G₂, hG₂⟩ :=
    Rep.mkIso (Representation.Equiv.mk φ fun g ↦ LinearMap.ext fun x ↦ hφπ g x)
  exact ⟨(ObjectProperty.ι _).mapIso ((Functor.FullyFaithful.ofFullyFaithful R).preimageIso i)⟩

end Langlands.Henniart.Laumon
