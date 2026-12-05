import Langlands.AbelianScheme.RegularModel.ModelComponentMultidegree
import Langlands.AbelianScheme.RegularModel.PicardTorsionSequenceAlgebra
import Langlands.AlgebraicGeometry.Modules.LineBundlePrincipalSectionExtension
import Langlands.AlgebraicGeometry.Picard.DiscreteValuationRingSelfProductLineBundleExtensionProof
import Langlands.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_isFrameOn_of_pullback_iso_unit

/-! # The Picard torsion sequence of a regular model: proof -/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry TopologicalSpace IsLocalRing
open scoped BigOperators AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard
open Scheme.IdealSheafData

private def actualLineBundle {X : Scheme.{u}} (M : X.Modules) [M.IsInvertible] :
    LineBundle X :=
  ⟨M, fun z ↦ by
    obtain ⟨U, hz, ⟨e⟩⟩ := Scheme.Modules.IsInvertible.exists_isoUnit (M := M) z
    exact ⟨U, hz, ⟨(Scheme.Modules.restrictFunctorIsoPullback U.ι).app M ≪≫ e⟩⟩⟩

private theorem invertible_actualLineBundle {X : Scheme.{u}} (L : LineBundle X) :
    L.obj.IsInvertible := by
  constructor
  intro z
  obtain ⟨U, hz, ⟨e⟩⟩ := L.property z
  exact ⟨U, hz, ⟨(Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app L.obj ≪≫ e⟩⟩

private theorem surjective_picard_restrict {C X : Scheme.{u}} [IsRegular X] [IsLocallyNoetherian X]
    (i : C ⟶ X) [IsOpenImmersion i] :
    Function.Surjective (Scheme.Pic.mapHom i) := by
  intro L
  let M := (fromSkeleton C.Modules).obj L.val
  obtain ⟨N, ⟨e⟩⟩ := openImmersionLineBundleExtension X C i
    (fun z _ ↦ IsRegular.uniqueFactorizationMonoid_stalk (X := X) z) (actualLineBundle M)
  let := invertible_actualLineBundle N
  refine ⟨Scheme.Pic.ofIsInvertible N.obj, Scheme.Pic.eq_iff_nonempty_iso.mpr ?_⟩
  exact ⟨fromSkeletonToSkeletonIso _ ≪≫
    (Scheme.Modules.pullback i).mapIso (Scheme.Pic.ofIsInvertibleIso _) ≪≫ e⟩

private theorem exists_chartwiseCartier_section_of_principalOpen_trivial
    {X : Scheme.{u}} [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
    (M : X.Modules) [M.IsInvertible] (f : Γ(X, ⊤)) (hn : (X.basicOpen f : Set X).Nonempty)
    (e : (Scheme.Modules.pullback (X.basicOpen f).ι).obj M ≅ 𝟙_ (X.basicOpen f).toScheme.Modules) :
    ∃ (J : X.IdealSheafData) (_ : J.IsInvertible),
      (∀ y ∈ X.basicOpen f, y ∉ J.support) ∧ Nonempty (M ≅ J.toModulesᵛ) := by
  let W := X.basicOpen f
  let L := actualLineBundle M
  obtain ⟨s, hs⟩ := Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit W e
  obtain ⟨n, t₀, ht₀⟩ := Langlands.SchemeModule.PrincipalSectionExtension.exists_global L f s
  let t : Γ(M, ⊤) := t₀
  have ht : M.presheaf.map (homOfLE (X.basicOpen_le f)).op t =
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op f) ^ n • s := ht₀
  let φ := Scheme.Modules.homOfGlobalSection M t
  let J := Scheme.Modules.Hom.zeroLocus φ
  have : SheafOfModules.IsInvertible.{u, u, u} M := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible M
  have : SheafOfModules.IsInvertible.{u, u, u} (𝟙_ X.Modules) :=
    SheafOfModules.instIsInvertibleUnit.{u, u, u} (R := X.ringCatSheaf)
  have hdisj (y : X) (hy : y ∈ W) : y ∉ J.support := by
    obtain ⟨U, hU, hyU, hUW⟩ := exists_isAffineOpen_mem_and_subset hy
    have hUW' : U ≤ W := hUW
    let b := M.presheaf.map (homOfLE hUW).op s
    let a := X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op f
    have hb : Scheme.Modules.IsFreeGenerator b :=
      fun V hVU ↦ (hs.map (homOfLE hUW)).bijective hVU (hVU.trans hUW)
    have hu : IsUnit a := by
      have h := (X.toRingedSpace.isUnit_res_basicOpen f).map
        (X.presheaf.map (homOfLE hUW).op).hom
      change IsUnit (X.presheaf.map (homOfLE hUW).op
        (X.presheaf.map (homOfLE (X.basicOpen_le f)).op f)) at h
      have hcomp := Scheme.presheaf_map_homOfLE_map_homOfLE_apply hUW' (X.basicOpen_le f) f
      change IsUnit (X.presheaf.map (homOfLE (hUW'.trans (X.basicOpen_le f))).op f)
      rw [← hcomp]
      exact h
    have he : φ.app U (1 : Γ(X, U)) = a ^ n • b := by
      show (Scheme.Modules.homOfGlobalSection M t).app U (1 : Γ(X, U)) = a ^ n • b
      rw [Scheme.Modules.homOfGlobalSection_app_one,
        ← Scheme.Modules.presheaf_map_homOfLE_map_homOfLE (X.basicOpen_le f) hUW', ht,
        Scheme.Modules.map_smul, map_pow, Scheme.presheaf_map_map_apply]
      try rfl
    rw [mem_support_iff_of_mem (U := ⟨U, hU⟩) hyU, φ.ideal_zeroLocus ⟨U, hU⟩
      (Scheme.Modules.isFreeGenerator_one U) hb he, Ideal.span_singleton_eq_top.mpr (hu.pow n)]
    simpa using hyU
  have hφ : φ ≠ 0 := by
    intro h
    have hb : J = ⊥ := (Scheme.Modules.Hom.zeroLocus_eq_bot_iff φ).mpr h
    obtain ⟨y, hy⟩ := hn
    rw [hb, support_bot] at hdisj
    exact hdisj y hy trivial
  have hJ : J.IsInvertible := Scheme.Modules.Hom.isInvertible_zeroLocus hφ
  obtain ⟨eJ⟩ := φ.nonempty_iso_dual_toModules_tensorObj hJ
  exact ⟨J, hJ, hdisj, ⟨eJ ≪≫ ρ_ _⟩⟩

section Models

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {C X : Scheme.{u}}
  (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X)
  (hmodel : IsRegularProperModel c x i)

local notation "ι" => modelClosedFibreι x
set_option quotPrecheck false in
local notation "I" => fun s : ModelComponentIndex x ↦ (modelComponentι x s).ker

include hmodel in
private theorem range_modelGenericFibre_eq_basicOpen {π : R} (hπ : Irreducible π) :
    Set.range i = (X.basicOpen (((Scheme.ΓSpecIso (.of R)).inv ≫ x.appTop) π) : Set X) := by
  let b := Spec.algebraMap R K
  have := isLocalizationAway_fractionRing_of_dvr R K hπ
  have hb : Set.range b = (PrimeSpectrum.basicOpen π : Set (PrimeSpectrum R)) :=
    PrimeSpectrum.localization_away_comap_range K π
  let e := hmodel.2.2.2.isoPullback
  have he : e.hom ≫ pullback.fst x b = i := hmodel.2.2.2.isoPullback_hom_fst
  rw [← he, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr e.hom.surjective, Set.image_univ,
    Scheme.Pullback.range_fst, hb]
  exact congrArg (fun U : X.Opens ↦ (U : Set X))
    ((congrArg (x ⁻¹ᵁ ·) (basicOpen_eq_of_affine π).symm).trans
      (Scheme.preimage_basicOpen_top x _))

include hmodel in
private theorem range_modelGenericFibre_eq_compl :
    Set.range i = ((ι).ker.support : Set X)ᶜ := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [range_modelGenericFibre_eq_basicOpen c x i hmodel hπ, ker_modelClosedFibre_eq_uniformizer x hπ,
    coe_support_ofIdealTop, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton, compl_compl]

private theorem modelVerticalClass_factorization
    {V : Type v} [Fintype V] [Fintype (ModelComponentIndex x)]
    (e : V ≃ ModelComponentIndex x) (hI : ∀ s, (I s).IsInvertible)
    (J : X.IdealSheafData) (hJ : J.IsInvertible) (n : ModelComponentIndex x → ℕ)
    (hn : J = ∏ s, (I s) ^ n s) :
    (modelVerticalClass x e hI (fun j ↦ (n (e j) : ℤ))).toMul = dualIdealPic J hJ := by
  have hrew : (∏ j, (I (e j)) ^ n (e j)) = ∏ s, (I s) ^ n s :=
    Fintype.prod_equiv e _ _ fun _ ↦ rfl
  exact (modelVerticalClass_of_nat x e hI (n ∘ e)).trans
    (dualIdealPic_congr (hrew.trans hn.symm) _ hJ)

include hmodel in
private theorem picard_restrict_componentClass_eq_one
    (t : ModelComponentIndex x) (hI : (I t).IsInvertible) :
    Scheme.Pic.mapHom i (dualIdealPic (I t) hI) = 1 := by
  have htop : (I t).comap i = ⊤ := by
    apply (support_eq_bot_iff _).mp
    apply SetLike.coe_injective
    ext z
    simp only [coe_support_comap, Set.mem_preimage, Closeds.coe_bot, Set.mem_empty_iff_false]
    rw [iff_false]
    intro hz
    have hg : i z ∉ (ι).ker.support := by
      change i z ∈ ((ι).ker.support : Set X)ᶜ
      rw [← range_modelGenericFibre_eq_compl c x i hmodel]
      exact Set.mem_range_self _
    exact hg (modelComponent_support_le_closedFibre x t hz)
  have hcomap : ((I t).comap i).IsInvertible := htop.symm ▸ isInvertible_top
  obtain ⟨e⟩ := hI.nonempty_pullback_dual_toModules_iso i hcomap
  let M := (I t).toModulesᵛ
  let : M.IsInvertible := hI.isInvertible_dual_toModules
  let : ((I t).comap i).toModulesᵛ.IsInvertible := hcomap.isInvertible_dual_toModules
  have htclass : dualIdealPic ((I t).comap i) hcomap = 1 :=
    (dualIdealPic_congr (X := C) htop hcomap _).trans dualIdealPic_one
  change Scheme.Pic.map i (Scheme.Pic.ofIsInvertible M) = 1
  rw [← htclass]
  exact (Scheme.Pic.eq_ofIsInvertible_iff _ _).mpr ⟨fromSkeletonToSkeletonIso _ ≪≫
    (Scheme.Modules.pullback i).mapIso (Scheme.Pic.ofIsInvertibleIso M) ≪≫ e⟩

include hmodel in
private theorem exact_modelVerticalClass_restrict
    (hc : IsSmoothProperCurve c) {V : Type v} [Fintype V] [Fintype (ModelComponentIndex x)]
    (e : V ≃ ModelComponentIndex x) (hI : ∀ s, (I s).IsInvertible) :
    Function.Exact (modelVerticalClass x e hI) (Scheme.Pic.mapHom i).toAdditive := by
  let : IsRegular X := hmodel.1
  let : IsProper x := hmodel.2.1
  let : Flat x := hmodel.2.2.1
  let : IsIntegral X := regularProperModel_isIntegral c x i hc hmodel
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace x
  let : X.IsSeparated := ⟨by
    rw [← terminal.comp_from x]
    infer_instance⟩
  let : GeometricallyConnected c := hc.2.2
  let : ConnectedSpace C := GeometricallyConnected.connectedSpace_of_subsingleton c
  let : IsOpenImmersion (Spec.algebraMap R K) := isOpenImmersion_spec_fractionRing_of_dvr R K
  let : IsOpenImmersion i := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hmodel.2.2.2.flip inferInstance
  intro L
  constructor
  · intro hL
    let M := (fromSkeleton X.Modules).obj L.toMul.val
    obtain ⟨eL⟩ := Scheme.Pic.eq_iff_nonempty_iso.mp
      (show Scheme.Pic.map i L.toMul = 1 from hL)
    let isoC : (Scheme.Modules.pullback i).obj M ≅ 𝟙_ C.Modules :=
      (fromSkeletonToSkeletonIso _).symm ≪≫ eL ≪≫ Scheme.Pic.oneIso
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
    let f := ((Scheme.ΓSpecIso (.of R)).inv ≫ x.appTop) π
    let W := X.basicOpen f
    have hW : Set.range i = (W : Set X) := range_modelGenericFibre_eq_basicOpen c x i hmodel hπ
    have hr : Set.range i = Set.range W.ι := hW.trans W.range_ι.symm
    let j := IsOpenImmersion.isoOfRangeEq i W.ι hr
    let isoW : (Scheme.Modules.pullback W.ι).obj M ≅ 𝟙_ W.toScheme.Modules :=
      (Scheme.Modules.pullbackCongr (IsOpenImmersion.isoOfRangeEq_inv_fac i W.ι hr).symm).app M ≪≫
      (Scheme.Modules.pullbackComp j.inv i).symm.app M ≪≫
      (Scheme.Modules.pullback j.inv).mapIso isoC ≪≫ Scheme.Modules.pullbackObjUnitIso _
    have hne : (W : Set X).Nonempty := hW ▸ Set.range_nonempty i
    obtain ⟨J, hJ, hdisj, ⟨eJ⟩⟩ :=
      exists_chartwiseCartier_section_of_principalOpen_trivial M f hne isoW
    have hJs : J.support ≤ (ι).ker.support := by
      intro z hz
      by_contra ht
      have hw : z ∈ W := by
        change z ∈ (W : Set X)
        rw [← hW, range_modelGenericFibre_eq_compl c x i hmodel]
        exact ht
      exact hdisj z hw hz
    obtain ⟨n, hn⟩ := exists_eq_prod_modelComponentIdeals x hI J hJ hJs
    refine ⟨fun j ↦ (n (e j) : ℤ), ?_⟩
    change (modelVerticalClass x e hI (fun j ↦ (n (e j) : ℤ))).toMul = L.toMul
    rw [modelVerticalClass_factorization x e hI J hJ n hn]
    let : J.toModulesᵛ.IsInvertible := hJ.isInvertible_dual_toModules
    exact ((Scheme.Pic.eq_ofIsInvertible_iff L.toMul _).mpr ⟨eJ⟩).symm
  · rintro ⟨a, rfl⟩
    change (Scheme.Pic.mapHom i).toAdditive (∑ j, a j • Additive.ofMul _) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_zsmul]
    have h := picard_restrict_componentClass_eq_one c x i hmodel (e j) (hI (e j))
    change a j • Additive.ofMul (Scheme.Pic.mapHom i (dualIdealPic (I (e j)) (hI (e j)))) = 0
    rw [h]
    exact smul_zero _

end Models

/-- The restriction on Picard torsion and the class in the numerical cokernel
form an exact sequence when a component has multiplicity one. -/
theorem regularModelPicardTorsionSequence : RegularModelPicardTorsionSequenceStatement.{u} := by
  intro R K _ _ _ _ _ _ C X c x i hc hmodel D ⟨j, hj⟩ h hh
  let : IsProper x := hmodel.2.1
  let : IsRegular X := hmodel.1
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian x
  let : IsOpenImmersion (Spec.algebraMap R K) := isOpenImmersion_spec_fractionRing_of_dvr R K
  let : IsOpenImmersion i := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hmodel.2.2.2.flip inferInstance
  let : Finite (ModelComponentIndex x) := finite_modelComponentIndex x
  let : Fintype (ModelComponentIndex x) := Fintype.ofFinite _
  let e := D.components
  have hI : ∀ s, (modelComponentι x s).ker.IsInvertible :=
    isInvertible_modelComponent_ker c x i hc hmodel
  have hD (s : ModelComponentIndex x) : topologicalKrullDim (modelComponent x s) ≤ 1 :=
    (topologicalKrullDim_modelComponent c x i hc hmodel s).le
  let vertical := modelVerticalClass x e hI
  let restrict := (Scheme.Pic.mapHom i).toAdditive
  let multidegree := modelNormalizedMultidegree x e hD
  have hprincipal : vertical D.type.multiplicity = 0 := by
    obtain ⟨n, hn, hlen⟩ := modelClosedFibre_factorization c x i hc hmodel
    have hmult : D.type.multiplicity = fun t ↦ (n (e t) : ℤ) := by
      funext t
      have ht := ENat.natCast_inj.mp ((D.multiplicity_eq t).symm.trans (hlen (e t)).2)
      rw [← ht, Int.toNat_of_nonneg (D.type.multiplicity_pos t).le]
    let J := (modelClosedFibreι x).ker
    obtain ⟨hJ, ⟨eJ⟩⟩ := modelClosedFibre_principal c x i hc hmodel
    rw [hmult]
    change (modelVerticalClass x e hI (fun t ↦ (n (e t) : ℤ))).toMul = 1
    rw [modelVerticalClass_factorization x e hI J hJ n hn]
    let : J.toModulesᵛ.IsInvertible := hJ.isInvertible_dual_toModules
    have : SheafOfModules.IsInvertible.{u, u, u} (𝟙_ X.Modules) :=
      SheafOfModules.instIsInvertibleUnit.{u, u, u} (R := X.ringCatSheaf)
    have : Scheme.Modules.IsInvertible (𝟙_ X.Modules) :=
      Scheme.Modules.IsInvertible.of_sheafOfModules _
    exact (Scheme.Pic.ofIsInvertible_eq_of_iso eJ).trans Scheme.Pic.ofIsInvertible_unit
  have hdegree (a : Fin D.type.n → ℤ) : multidegree (vertical a) = D.type.degreeMatrix.mulVec a := by
    rw [show multidegree (vertical a) = _ from modelNormalizedMultidegree_verticalClass x e hI hD a]
    congr 1
    ext t l
    exact congrArg₂ (· / ·) (D.intersection_eq t l).symm (D.constantDegree_eq t).symm
  obtain ⟨degree, hδ, ht, he⟩ := picardTorsionSequence_of_verticalDivisors D.type hj
    vertical restrict multidegree hprincipal
    (exact_modelVerticalClass_restrict c x i hmodel hc e hI) (surjective_picard_restrict i)
    hdegree h hh
  refine ⟨degree, fun L ↦ (hδ (Additive.ofMul L)).trans ?_, ht, he⟩
  congr 1
  funext t
  exact congrArg (fun w : ℤ ↦
    (modelComponentHom x (e t)).picDegree (Scheme.Pic.mapHom (modelComponentι x (e t)) L) / w)
    (D.constantDegree_eq t).symm

end Langlands.AbelianScheme
