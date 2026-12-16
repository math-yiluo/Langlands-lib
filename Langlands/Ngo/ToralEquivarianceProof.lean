import Langlands.Ngo.ToralEquivariance

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Langlands.Ngo

/-- Transport preserves the split quotient, translations, discriminant and regular loci. -/
theorem toralEquivariance : ToralEquivarianceStatement := by
  intro k _ ι ι' _ _ X X' Y Y' _ _ _ _ P Q e
  let i := CommRingCat.ofHom (toralInvariants k P).val.toRingHom
  let j := CommRingCat.ofHom (toralInvariants k Q).val.toRingHom
  let f := CommRingCat.ofHom (toralAlgebraEquiv k e).toAlgHom.toRingHom
  let g := CommRingCat.ofHom (toralInvariantsEquiv k e).toAlgHom.toRingHom
  have sq : (toralSpaceIso k e).hom.left ≫ (toralCover k P).left =
      (toralCover k Q).left ≫ (toralBaseIso k e).hom.left := by
    exact (Spec.map_comp i f).symm.trans ((congrArg Spec.map (show i ≫ f = g ≫ j by rfl)).trans
      (Spec.map_comp g j))
  have hd : toralInvariantsEquiv k e (rootDiscriminant k P) = rootDiscriminant k Q := by
    let := Fintype.ofFinite ι
    let := Fintype.ofFinite ι'
    apply Subtype.ext
    rw [toralInvariantsEquiv_val, rootDiscriminant_val, rootDiscriminant_val, map_prod]
    apply Fintype.prod_equiv e.indexEquiv
    intro a
    rw [toralAlgebraEquiv_linear]
    simp [RootPairing.Hom.root_weightMap_apply]
  have hu : (toralBaseIso k e).hom.left ⁻¹ᵁ toralRegular k P = toralRegular k Q := by
    exact (SpecMap_preimage_basicOpen g (rootDiscriminant k P)).trans
      (congrArg PrimeSpectrum.basicOpen hd)
  refine ⟨Over.OverMorphism.ext sq, ?_, hd, hu, ?_⟩
  · intro w
    let a := CommRingCat.ofHom (toralAction k P w⁻¹).toRingHom
    let b := CommRingCat.ofHom (toralAction k Q (toralWeylEquiv e w)⁻¹).toRingHom
    have h : a ≫ f = f ≫ b := by
      ext x
      change toralAlgebraEquiv k e (toralAction k P w⁻¹ x) =
        toralAction k Q (toralWeylEquiv e w)⁻¹ (toralAlgebraEquiv k e x)
      rw [toralAlgebraEquiv_action, map_inv]
    exact (Spec.map_comp a f).symm.trans ((congrArg Spec.map h).trans (Spec.map_comp f b))
  · unfold toralRegularSource
    rw [← Scheme.Hom.comp_preimage, sq, Scheme.Hom.comp_preimage, hu]

end Langlands.Ngo
