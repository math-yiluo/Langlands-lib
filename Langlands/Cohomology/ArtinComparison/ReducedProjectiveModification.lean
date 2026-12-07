import StacksFrontier.AlgebraicGeometry.Properties.NormalCoproduct
import StacksFrontier.AlgebraicGeometry.ProperCoherentImage.ChowProjective
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.DegreeZero
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.CompletionVanishingDescends
import StacksFrontier.AlgebraicGeometry.Variety.GeometricFieldChange.QuasiFiniteCodimensionOne

/-! # Reduced projective modifications of normal schemes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

universe u

/-- The ideal sheaf cutting out the reduced closure of an open subscheme. -/
def Scheme.Opens.reducedClosureIdeal {Y : Scheme.{u}} (V : Y.Opens) : Y.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (Closeds.closure (V : Set Y))

private theorem isProjectiveMorphism_precomp_closedImmersion {T Y X : Scheme.{u}}
    (i : T ⟶ Y) [IsClosedImmersion i] (p : Y ⟶ X) (hp : IsProjectiveMorphism p) :
    IsProjectiveMorphism (i ≫ p) := by
  obtain ⟨n, j, hj, hjp⟩ := hp
  exact ⟨n, i ≫ j, inferInstance, by rw [Category.assoc, hjp]⟩

set_option backward.isDefEq.respectTransparency.types false in
private theorem exists_reduced_projectiveModification {X S : Scheme.{u}} (f : X ⟶ S)
    [IsReduced X] [IsAffine S] [IsNoetherian S] [IsProper f] :
    ∃ (Y : Scheme.{u}) (p : Y ⟶ X) (U : X.Opens), IsReduced Y ∧
      IsProjectiveMorphism p ∧ IsProjectiveMorphism (p ≫ f) ∧
      Dense (U : Set X) ∧ Dense ((p ⁻¹ᵁ U : Y.Opens) : Set Y) ∧ IsIso (p ∣_ U) := by
  obtain ⟨Y, p, U, _, _, hp, hpf, hU, hIso⟩ :=
    exists_isProjectiveMorphism_chowModification_of_isAffine f
  let V := p ⁻¹ᵁ U
  let I := V.reducedClosureIdeal
  let k := I.subschemeι
  let g := k ≫ p
  have hredV : IsReduced V.toScheme := isReduced_of_isOpenImmersion (p ∣_ U)
  have hred : IsReduced I.subscheme := by
    change IsReduced (Scheme.IdealSheafData.vanishingIdeal _).subscheme
    infer_instance
  have hRange : Set.range k = closure (V : Set Y) :=
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have hSurj : Surjective (k ∣_ V) := by
    constructor
    intro x
    obtain ⟨y, hy⟩ := hRange.ge (subset_closure x.property)
    refine ⟨⟨y, ?_⟩, ?_⟩
    · change k y ∈ V
      exact hy ▸ x.property
    · exact Subtype.ext ((morphismRestrict_base_coe k V _).trans hy)
  have hIsoK : IsIso (k ∣_ V) := isIso_of_isClosedImmersion_of_surjective _
  have hDense : Dense ((g ⁻¹ᵁ U : I.subscheme.Opens) : Set I.subscheme) := by
    change Dense (k ⁻¹' (V : Set Y))
    rw [dense_iff_closure_eq, k.isClosedEmbedding.isEmbedding.closure_eq_preimage_closure_image,
      Set.image_preimage_eq_of_subset (subset_closure.trans hRange.ge), ← hRange,
      Set.preimage_range]
  refine ⟨I.subscheme, g, U, hred, isProjectiveMorphism_precomp_closedImmersion k p hp,
    ?_, hU, hDense, ?_⟩
  · rw [show g ≫ f = k ≫ (p ≫ f) from Category.assoc _ _ _]
    exact isProjectiveMorphism_precomp_closedImmersion k (p ≫ f) hpf
  · rw [show g = k ≫ p from rfl, morphismRestrict_comp]
    change IsIso ((k ∣_ V) ≫ (p ∣_ U))
    infer_instance

private theorem isIso_c_of_denseOpenIntegral {X Y : Scheme.{u}} (p : Y ⟶ X)
    [IsIntegral X] [IsNormal X] [IsLocallyNoetherian X] [IsReduced Y] [IsProper p] (U : X.Opens)
    (hU : Dense (U : Set X)) (hV : Dense ((p ⁻¹ᵁ U : Y.Opens) : Set Y))
    (hIso : IsIso (p ∣_ U)) : IsIso p.c := by
  have : Nonempty U := hU.nonempty.to_subtype
  have hUirr : IrreducibleSpace U.toScheme := U.ι.isOpenEmbedding.irreducibleSpace
  have hVirr : IrreducibleSpace (p ⁻¹ᵁ U).toScheme :=
    (p ∣_ U).homeomorph.irreducibleSpace_iff.mpr hUirr
  have hYirr : IrreducibleSpace Y := by
    rw [irreducibleSpace_def]
    change IsIrreducible (Set.univ : Set Y)
    rw [← hV.closure_eq, isIrreducible_iff_closure]
    exact @IsIrreducible.of_subtype _ _ _ hVirr
  have hY : IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced Y
  have hNY : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  apply isIso_c_of_isBirational_of_isNormal p
  exact isBirational_of_isIso_morphismRestrict p U hIso
    (fun _ hx ↦ scheme_genericPoints_mem_dense_open Y (p ⁻¹ᵁ U).isOpen hV hx)
    (fun _ hx ↦ scheme_genericPoints_mem_dense_open X U.isOpen hU hx)

private theorem isIso_restrict_restrict_of_isIso {X Y : Scheme.{u}} (p : Y ⟶ X)
    (U W : X.Opens) [IsIso (p ∣_ U)] : IsIso ((p ∣_ W) ∣_ (W.ι ⁻¹ᵁ U)) := by
  apply (Arrow.isIso_iff_isIso_of_isIso (morphismRestrictRestrict p W _).hom).mpr
  have h := (Arrow.isIso_iff_isIso_of_isIso
    (morphismRestrictRestrict p U (U.ι ⁻¹ᵁ W)).hom).mp inferInstance
  have e : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = W.ι ''ᵁ (W.ι ⁻¹ᵁ U) := by
    rw [U.ι.image_preimage_eq_opensRange_inf, W.ι.image_preimage_eq_opensRange_inf,
      U.opensRange_ι, W.opensRange_ι, inf_comm]
  exact (Arrow.isIso_iff_isIso_of_isIso (morphismRestrictEq p e).hom).mp h

private theorem isIso_app_of_denseOpenIntegral {X Y : Scheme.{u}} (p : Y ⟶ X)
    [IsNormal X] [IsLocallyNoetherian X] [IsReduced Y] [IsProper p] (U W : X.Opens)
    (hU : Dense (U : Set X)) (hV : Dense ((p ⁻¹ᵁ U : Y.Opens) : Set Y))
    [IsIso (p ∣_ U)] [IsIntegral W.toScheme] : IsIso (p.app W) := by
  have hN : IsLocallyNoetherian W.toScheme := isLocallyNoetherian_of_isOpenImmersion W.ι
  have hU₀ : Dense ((W.ι ⁻¹ᵁ U : W.toScheme.Opens) : Set W.toScheme) :=
    hU.preimage W.ι.isOpenEmbedding.isOpenMap
  have hV₀ : Dense (((p ∣_ W) ⁻¹ᵁ (W.ι ⁻¹ᵁ U)) : Set (p ⁻¹ᵁ W).toScheme) := by
    rw [← Scheme.Hom.comp_preimage, morphismRestrict_ι, Scheme.Hom.comp_preimage]
    exact hV.preimage (p ⁻¹ᵁ W).ι.isOpenEmbedding.isOpenMap
  have hc := isIso_c_of_denseOpenIntegral (p ∣_ W) (W.ι ⁻¹ᵁ U) hU₀ hV₀
    (isIso_restrict_restrict_of_isIso p U W)
  have htop : IsIso (p ∣_ W).appTop := by
    change IsIso ((p ∣_ W).c.app (Opposite.op ⊤))
    infer_instance
  exact Stacks.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.isIso_app_of_isIso_appTop_morphismRestrict
    p W htop

private theorem isBasis_integral_opens (X : Scheme.{u}) [IsLocallyNoetherian X] [IsNormal X] :
    Opens.IsBasis (Set.range (fun V : {V : X.Opens // IsIntegral V.toScheme} ↦ V.1)) := by
  obtain ⟨ι, Z, _, hIntegral, ⟨e⟩⟩ :=
    (isNormal_iff_exists_iso_coproduct_integral_normal X).mp inferInstance
  apply Opens.isBasis_iff_nbhd.mpr
  intro W x hx
  obtain ⟨i, z, hz⟩ := (sigmaOpenCover Z).exists_eq (e.hom x)
  let j := Sigma.ι Z i ≫ e.inv
  have hxV : x ∈ j.opensRange := by
    refine ⟨z, ?_⟩
    change e.inv ((sigmaOpenCover Z).f i z) = x
    rw [hz, ← Scheme.Hom.comp_apply, e.hom_inv_id]
    rfl
  let V : X.Opens := W ⊓ j.opensRange
  have hxV' : x ∈ V := ⟨hx, hxV⟩
  have hRange : Set.range V.ι ⊆ Set.range j := by
    rw [Scheme.Opens.range_ι]
    exact inf_le_right
  let lift := IsOpenImmersion.lift j V.ι hRange
  have hOpen : IsOpenImmersion (lift ≫ j) := by
    simpa only [lift, IsOpenImmersion.lift_fac] using
      (inferInstance : IsOpenImmersion V.ι)
  have : IsOpenImmersion lift := IsOpenImmersion.of_comp _ j
  have : Nonempty V.toScheme := ⟨⟨x, hxV'⟩⟩
  have : IsIntegral (Z i) := hIntegral i
  have hV : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion lift
  exact ⟨V, ⟨⟨V, hV⟩, rfl⟩, hxV', inf_le_left⟩

private theorem isIso_c_of_denseOpen {X Y : Scheme.{u}} (p : Y ⟶ X)
    [IsNormal X] [IsLocallyNoetherian X] [IsReduced Y] [IsProper p] (U : X.Opens)
    (hU : Dense (U : Set X)) (hV : Dense ((p ⁻¹ᵁ U : Y.Opens) : Set Y))
    [IsIso (p ∣_ U)] : IsIso p.c := by
  let φ : X.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat p.base).obj Y.sheaf := ⟨p.c⟩
  have : IsIso φ := TopCat.Sheaf.isIso_iff_isIso_basis (isBasis_integral_opens X)
    (fun W ↦ by
      let : IsIntegral W.1.toScheme := W.2
      exact isIso_app_of_denseOpenIntegral p U W.1 hU hV)
  exact (TopCat.Sheaf.forget CommRingCat _).map_isIso φ

/-- A proper normal scheme over an affine Noetherian base has a projective
modification with reduced projective source and unchanged direct image of
the structure sheaf. -/
theorem exists_projectiveModification_isIso_c {X S : Scheme.{u}} (f : X ⟶ S)
    [IsNormal X] [IsAffine S] [IsNoetherian S] [IsProper f] :
    ∃ (Y : Scheme.{u}) (p : Y ⟶ X), IsReduced Y ∧ IsProjectiveMorphism (p ≫ f) ∧
      IsProjectiveMorphism p ∧ IsIso p.c := by
  obtain ⟨Y, p, U, hred, hproj, hprojComp, hU, hV, hIso⟩ :=
    exists_reduced_projectiveModification f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsProper p := isProper_of_isProjectiveMorphism _ hproj
  exact ⟨Y, p, hred, hprojComp, hproj, isIso_c_of_denseOpen p U hU hV⟩

end AlgebraicGeometry
