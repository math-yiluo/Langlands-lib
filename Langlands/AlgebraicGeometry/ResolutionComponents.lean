import Langlands.AlgebraicGeometry.Morphisms.FiniteCoproduct
import Langlands.AlgebraicGeometry.ResolutionGeometry
import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Langlands.AlgebraicGeometry.LocalDomainIntegralComponents

/-! # Resolution from integral components -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

universe u

variable {X : Scheme.{u}}

private theorem mem_componentOpen_subset [IsNoetherian X] (C : irreducibleComponents X)
    {x : X} (hx : x ∈ X.irreducibleComponentOpen C) : x ∈ (C : Set X) := by
  by_contra hxC
  change x ∉ ⋃₀ (irreducibleComponents X \ {(C : Set X)}) at hx
  apply hx
  refine ⟨irreducibleComponent x, ⟨irreducibleComponent_mem_irreducibleComponents x, ?_⟩,
    mem_irreducibleComponent⟩
  intro h
  exact hxC ((Set.mem_singleton_iff.mp h) ▸ mem_irreducibleComponent)

private theorem mem_componentOpen_of_isDomain_stalk [IsNoetherian X] (C : irreducibleComponents X)
    {x : X} [IsDomain (X.presheaf.stalk x)] (hxC : x ∈ (C : Set X)) :
    x ∈ X.irreducibleComponentOpen C := by
  change x ∉ ⋃₀ (irreducibleComponents X \ {(C : Set X)})
  rintro ⟨Z, ⟨hZ, hZC⟩, hxZ⟩
  exact hZC (Set.mem_singleton_iff.mpr
    (congrArg Subtype.val (irreducibleComponent_eq_of_stalk_isDomain x ⟨Z, hZ⟩ C hxZ hxC)))

private noncomputable def componentIdeal (C : irreducibleComponents X) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨C, isClosed_of_mem_irreducibleComponents (C : Set X) C.2⟩

private theorem range_componentIdeal_ι (C : irreducibleComponents X) :
    Set.range (componentIdeal C).subschemeι = (C : Set X) := by
  rw [Scheme.IdealSheafData.range_subschemeι]
  exact Scheme.IdealSheafData.coe_support_vanishingIdeal _

set_option backward.isDefEq.respectTransparency false in
private theorem isIntegral_componentIdeal (C : irreducibleComponents X) :
    IsIntegral (componentIdeal C).subscheme := by
  let I := componentIdeal C
  have : IrreducibleSpace I.subscheme := by
    apply Subtype.irreducibleSpace
    rw [← Scheme.IdealSheafData.range_subschemeι, range_componentIdeal_ι]
    exact C.2.1
  have : IsReduced I.subscheme := by
    refine (IsReduced.iff_of_openCover _ I.subschemeCover.openCover).mpr fun U ↦ ?_
    change X.affineOpens at U
    change IsReduced (Spec (.of (Γ(X, U.1) ⧸ I.ideal U)))
    apply (affine_isReduced_iff _).mpr
    apply (Ideal.isRadical_iff_quotient_reduced _).mp
    exact PrimeSpectrum.isRadical_vanishingIdeal _
  exact isIntegral_of_irreducibleSpace_of_isReduced _

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_sigmaDesc_restrict_of_unique {I : Type u} {Y : I → Scheme.{u}}
    (p : ∀ i, Y i ⟶ X) (i : I) (V : X.Opens)
    (hOther : ∀ j, j ≠ i → ∀ y : Y j, p j y ∉ V) (hi : IsIso (p i ∣_ V)) :
    IsIso (Sigma.desc p ∣_ V) := by
  let π := Sigma.desc p
  let U := π ⁻¹ᵁ V
  let j := Sigma.ι Y i
  have hPre : j ⁻¹ᵁ U = p i ⁻¹ᵁ V := by
    rw [← Scheme.Hom.comp_preimage, Sigma.ι_comp_desc]
  let e := j.resLE U (p i ⁻¹ᵁ V) hPre.ge
  have he : IsOpenImmersion e := by
    dsimp only [e, Scheme.Hom.resLE, j]
    infer_instance
  have hSurj : Function.Surjective e := by
    intro x
    obtain ⟨⟨k, y⟩, hy⟩ := (sigmaMk Y).surjective x.1
    have hy' : Sigma.ι Y k y = x.1 := by simpa using hy
    have hyV : p k y ∈ V := by
      have hx : π x.1 ∈ V := x.2
      rwa [← hy', ← Scheme.Hom.comp_apply, Sigma.ι_comp_desc] at hx
    have hk : k = i := by
      by_contra hki
      exact hOther k hki y hyV
    subst k
    refine ⟨⟨y, hyV⟩, Subtype.ext ?_⟩
    simpa only [e, Scheme.Hom.coe_resLE_apply] using hy'
  have : IsIso e := isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by
    apply TopologicalSpace.Opens.coe_inj.mp
    exact Set.range_eq_univ.mpr hSurj)
  have hcomp : e ≫ π ∣_ V = p i ∣_ V := by
    rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, morphismRestrict_ι]
    change e ≫ U.ι ≫ π = (p i ⁻¹ᵁ V).ι ≫ p i
    simp [e, j, π]
  apply (isIso_comp_left_iff e (π ∣_ V)).mp
  rw [hcomp]
  exact hi

set_option backward.isDefEq.respectTransparency false in
/-- Assemble resolutions of the integral components meeting the smooth locus. -/
noncomputable def SmoothLocusResolution.ofIntegral {k : Type u} [Field k]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    (hDomain : ∀ x : X, x ∈ f.smoothLocus → IsDomain (X.presheaf.stalk x))
    (resolve : ∀ {Z : Scheme.{u}} [IsIntegral Z] (g : Z ⟶ Spec (.of k))
      [LocallyOfFiniteType g] [QuasiCompact g], SmoothLocusResolution g) : SmoothLocusResolution f := by
  classical
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := HasAffineProperty.iff_of_isAffine (P := @QuasiCompact) |>.mp ‹_›
  have : IsNoetherian X := ⟨⟩
  let W := f.smoothLocus
  let I := { C : irreducibleComponents X // ((C : Set X) ∩ (W : Set X)).Nonempty }
  have : Finite (irreducibleComponents X) :=
    (finite_irreducibleComponents_of_isNoetherian (X := X)).to_subtype
  have : Finite I := inferInstanceAs (Finite { C : irreducibleComponents X //
    ((C : Set X) ∩ (W : Set X)).Nonempty })
  let Z (i : I) := (componentIdeal i.1).subscheme
  let j (i : I) : Z i ⟶ X := (componentIdeal i.1).subschemeι
  have hjRange (i : I) : Set.range (j i) = (i.1 : Set X) := range_componentIdeal_ι i.1
  let g (i : I) := j i ≫ f
  let R (i : I) : SmoothLocusResolution (g i) := by
    have : IsIntegral (Z i) := isIntegral_componentIdeal i.1
    exact resolve (g i)
  let Y (i : I) := (R i).source
  let p (i : I) : Y i ⟶ X := (R i).hom ≫ j i
  let π := Sigma.desc p
  let V (i : I) : X.Opens := W ⊓ X.irreducibleComponentOpen i.1
  have hSmooth (i : I) : Smooth ((V i).ι ≫ f) := by
    apply Scheme.Hom.smoothLocus_eq_top_iff.mp
    rw [← (V i).ι.preimage_smoothLocus_eq f]
    ext ⟨x, hx⟩
    exact iff_of_true hx.1 trivial
  have hReducedW : IsReduced W.toScheme := by
    apply +allowSynthFailures isReduced_of_isReduced_stalk
    intro x
    have : IsDomain (X.presheaf.stalk (W.ι x)) := hDomain x.1 x.2
    exact isReduced_of_injective (inv (W.ι.stalkMap x)).hom
      (asIso (W.ι.stalkMap x)).symm.commRingCatIsoToRingEquiv.injective
  have hNonempty (i : I) : ∃ z : Z i, j i z ∈ V i := by
    obtain ⟨x, hxC, hxW⟩ := i.2
    have : IsDomain (X.presheaf.stalk x) := hDomain x hxW
    have hr : x ∈ Set.range (j i) := (hjRange i).symm ▸ hxC
    obtain ⟨z, rfl⟩ := hr
    exact ⟨z, hxW, mem_componentOpen_of_isDomain_stalk i.1 hxC⟩
  have hLocal (i : I) : IsIso (p i ∣_ V i) ∧
      Dense (((p i) ⁻¹ᵁ W : (Y i).Opens) : Set (Y i)) := by
    let U := V i
    let J := j i
    let A := J ⁻¹ᵁ U
    have : IsReduced U.toScheme :=
      isReduced_of_isOpenImmersion (X.homOfLE (show U ≤ W from inf_le_left))
    have : Surjective (J ∣_ U) := ⟨by
      intro x
      have hxC := mem_componentOpen_subset i.1 x.2.2
      obtain ⟨z, hz⟩ : x.1 ∈ Set.range J := (hjRange i).symm ▸ hxC
      have hzU : z ∈ A := by
        change J z ∈ U
        rw [hz]
        exact x.2
      exact ⟨⟨z, hzU⟩, Subtype.ext (by simpa using hz)⟩⟩
    have hjIso : IsIso (J ∣_ U) := isIso_of_isClosedImmersion_of_surjective _
    have hASmooth : Smooth (A.ι ≫ g i) := by
      have := hSmooth i
      change Smooth (A.ι ≫ J ≫ f)
      rw [← Category.assoc, ← morphismRestrict_ι J U, Category.assoc]
      infer_instance
    have : IsIntegral (Z i) := isIntegral_componentIdeal i.1
    have hOpenA : IsOpen (A : Set (Z i)) := A.2
    have hDenseA : Dense (A : Set (Z i)) := hOpenA.dense (hNonempty i)
    obtain ⟨hqIso, hqDense⟩ := (R i).resolutionClauses A
    refine ⟨?_, ?_⟩
    · change IsIso (((R i).hom ≫ J) ∣_ U)
      rw [morphismRestrict_comp]
      infer_instance
    · have hle : (R i).hom ⁻¹ᵁ A ≤ p i ⁻¹ᵁ W :=
        (p i).preimage_mono (show U ≤ W from inf_le_left)
      exact (hqDense hDenseA).mono hle
  refine {
    source := ∐ Y
    hom := π
    smooth := ?_
    proper := ?_
    isIso_restrict := ?_
    dense_preimage := ?_ }
  · have hEq : π ≫ f = Sigma.desc (fun i ↦ p i ≫ f) :=
      Sigma.hom_ext _ _ (by simp [π])
    rw [hEq]
    refine FiniteCoproduct.smooth_sigmaDesc Y _ fun i ↦ ?_
    simpa only [p, g, Category.assoc] using (R i).smooth
  · refine FiniteCoproduct.isProper_sigmaDesc Y p fun i ↦ ?_
    have := (R i).proper
    change IsProper ((R i).hom ≫ j i)
    infer_instance
  · let O (i : I) := W.ι ⁻¹ᵁ X.irreducibleComponentOpen i.1
    have hCover : iSup O = ⊤ := by
      ext x
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      let C : irreducibleComponents X := ⟨irreducibleComponent x.1,
        irreducibleComponent_mem_irreducibleComponents x.1⟩
      let i : I := ⟨C, ⟨x.1, mem_irreducibleComponent, x.2⟩⟩
      have : IsDomain (X.presheaf.stalk (W.ι x)) := hDomain x.1 x.2
      exact TopologicalSpace.Opens.mem_iSup.mpr
        ⟨i, mem_componentOpen_of_isDomain_stalk C mem_irreducibleComponent⟩
    refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top
      (P := MorphismProperty.isomorphisms Scheme) O hCover).mpr fun i ↦ ?_
    have hImage : W.ι ''ᵁ O i = V i := by
      simp only [O, V, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    have hOther (l : I) (hne : l ≠ i) (y : Y l) : p l y ∉ V i := by
      intro hy
      have hxL : p l y ∈ (l.1 : Set X) := by
        rw [← hjRange l]
        exact ⟨(R l).hom y, rfl⟩
      have hxI := mem_componentOpen_subset i.1 hy.2
      have : IsDomain (X.presheaf.stalk (p l y)) := hDomain _ hy.1
      exact hne (Subtype.ext (irreducibleComponent_eq_of_stalk_isDomain (p l y) l.1 i.1 hxL hxI))
    exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (morphismRestrictRestrict π W (O i) ≪≫ morphismRestrictEq π hImage)).mpr
      (isIso_sigmaDesc_restrict_of_unique p i (V i) hOther (hLocal i).1)
  · intro x
    obtain ⟨⟨i, y⟩, rfl⟩ := (sigmaMk Y).surjective x
    rw [sigmaMk_mk]
    have hd : Dense (((Sigma.ι Y i) ⁻¹ᵁ π ⁻¹ᵁ W : (Y i).Opens) : Set (Y i)) := by
      rw [← Scheme.Hom.comp_preimage, Sigma.ι_comp_desc]
      exact (hLocal i).2
    exact closure_mono (Set.image_preimage_subset _ _)
      (mem_closure_image (Sigma.ι Y i).continuous.continuousAt (hd y))

end Langlands.AlgebraicGeometry
