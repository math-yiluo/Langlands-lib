/-
Copyright 2026 Anthropic, PBC.
Released under the Apache License 2.0. See licenses/Anthropic-FLT/LICENSE.

Modified in Langlands-lib on 27 November 2026. This file adapts the module
`Langlands.AbelianScheme.WeakNeronMappingPropertyOfLifting`, itself adapted from the Anthropic
Lean formalization of Fermat's Last Theorem, commit 6e837e75355538c7f80bab5b956861e86c4eacc2,
and the file
P2M/Sol/S_GoodReductionJacobian_AbelianSchemePropertyBundle_genericFibreRestrict_surjective_of_quasiCompact.lean
of that formalization. The valuative criterion for a proper scheme followed by a lift through
a morphism that is an isomorphism on generic fibres is replaced by the hypothesis that points
with values in the fraction field of a discrete valuation ring of ramification index one
extend. The abelian scheme in the surjectivity argument is replaced by a smooth separated
scheme with a relative group law and the weak Néron mapping property. The upstream license,
NOTICE and ATTRIBUTION.md are retained in licenses/Anthropic-FLT/.
-/
import Langlands.AbelianScheme.WeakNeronMappingPropertyOfLifting
import Langlands.AnthropicFLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension
import Langlands.AnthropicFLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_extension_of_diagonal_difference_extension
import Langlands.AnthropicFLT.P2M.Sol.S_GoodReductionJacobian_AbelianSchemePropertyBundle_genericFibreRestrict_surjective_of_quasiCompact

/-! # The Néron mapping property from extension of points over ramification index one -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme.WeakNeronPointExtension

open Langlands.AlgebraicGeometry Langlands.AbelianScheme.WeakNeronLifting

/-- Every point of `W` with values in the fraction field `F` of a discrete valuation ring `O`
of ramification index one over `R`, lying over the generic point of `Spec O`, extends to a
point of `W` with values in `O` over `R`. -/
def RamificationIndexOnePointExtension (R : Type u) [CommRing R] [IsLocalRing R] {W : Scheme.{u}}
    (w : W ⟶ Spec (CommRingCat.of R)) : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra R O]
    [IsLocalHom (algebraMap R O)], IsRamificationIndexOne R O →
    ∀ (F : Type u) [Field F] [Algebra O F] [IsFractionRing O F]
      (a : Spec (CommRingCat.of F) ⟶ W),
      a ≫ w = Spec.map (CommRingCat.ofHom (algebraMap O F)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R O)) →
      ∃ l : Spec (CommRingCat.of O) ⟶ W,
        Spec.map (CommRingCat.ofHom (algebraMap O F)) ≫ l = a ∧
          l ≫ w = Spec.map (CommRingCat.ofHom (algebraMap R O))

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
variable {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of R)}

open P2MW.S_AlgebraicGeometry_Scheme_PartialMap_mem_domain_toRationalMap_of_valuationRing_stalk.ValuativePartialMap
  in
/-- Local extension at a generic point of the closed fibre of a quasi-compact smooth test
scheme. -/
theorem exists_nhds_extension_of_quasiCompact [LocallyOfFiniteType w]
    [IsSeparated w] (hext : RamificationIndexOnePointExtension R w)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t] [QuasiCompact t]
    (uK : SchemeHomOver (pullback.snd t (specGenericFibreInclusion R K))
      (pullback.snd w (specGenericFibreInclusion R K)))
    (η : T) (hηs : t.base η = IsLocalRing.closedPoint R)
    (hgenη : ∀ y : T, y ⤳ η → t.base y = IsLocalRing.closedPoint R → y = η) :
    ∃ (U : T.Opens) (_ : η ∈ U) (g : SchemeHomOver (U.ι ≫ t) w),
      (genericFibreRestrict R K w (U.ι ≫ t) g).1 =
        pullback.map (U.ι ≫ t) (specGenericFibreInclusion R K) t
          (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ uK.1 := by
  classical
  have hoi : IsOpenImmersion (specGenericFibreInclusion R K) :=
    isOpenImmersion_spec_fractionRing_of_dvr R K
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian t
  have : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace t
  have : IsNoetherian T := {}
  have : IsReduced T := by
    have : ∀ x : T, _root_.IsReduced (T.presheaf.stalk x) := fun x =>
      have := (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing
        R t x).1
      inferInstance
    exact isReduced_of_isReduced_stalk T
  obtain ⟨hdom, hdvr⟩ :=
    AlgebraicGeometry.Smooth.isDiscreteValuationRing_stalk_of_forall_specializes R t η hηs hgenη
  let ξ : T := (T.fromSpecStalk η).base ⟨⊥, Ideal.isPrime_bot⟩
  have hξη : ξ ⤳ η := by
    have : ξ ∈ Set.range (T.fromSpecStalk η).base := ⟨_, rfl⟩
    rw [Scheme.range_fromSpecStalk] at this
    exact this
  have hξne : ξ ≠ η := by
    intro h
    have h2 : (T.fromSpecStalk η).base (IsLocalRing.closedPoint (T.presheaf.stalk η)) = η :=
      Scheme.fromSpecStalk_closedPoint
    have h3 : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (T.presheaf.stalk η)) =
        IsLocalRing.closedPoint (T.presheaf.stalk η) :=
      (T.fromSpecStalk η).isEmbedding.injective (h.trans h2.symm)
    exact IsDiscreteValuationRing.not_a_field (T.presheaf.stalk η)
      (congrArg PrimeSpectrum.asIdeal h3).symm
  have hξt : t.base ξ ≠ IsLocalRing.closedPoint R := fun h => hξne (hgenη ξ hξη h)
  have hcomp : ∀ Z ∈ irreducibleComponents T, η ∈ Z → Z = closure {ξ} := by
    intro Z hZ hηZ
    have hZirr : IsIrreducible Z := hZ.1
    have hZcl : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
    have hz : IsGenericPoint hZirr.genericPoint Z := hZirr.isGenericPoint_genericPoint hZcl
    have hzmem : hZirr.genericPoint ∈ Set.range (T.fromSpecStalk η).base := by
      rw [Scheme.range_fromSpecStalk]; exact hz.specializes hηZ
    obtain ⟨q, hq⟩ := hzmem
    have hξz : ξ ⤳ hZirr.genericPoint := by
      rw [← hq]
      refine Specializes.map ?_ (T.fromSpecStalk η).base.hom.continuous
      exact (PrimeSpectrum.le_iff_specializes _ q).mp
        (show (⊥ : Ideal (T.presheaf.stalk η)) ≤ q.asIdeal from bot_le)
    have h1 : Z ⊆ closure {ξ} := by
      rw [← hz.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hξz))
        isClosed_closure
    exact h1.antisymm (hZ.2 isIrreducible_singleton.closure h1)
  have hZ₀ : irreducibleComponent η ∈ irreducibleComponents T :=
    irreducibleComponent_mem_irreducibleComponents η
  have hZ₀eq : irreducibleComponent η = closure {ξ} := hcomp _ hZ₀ mem_irreducibleComponent
  let U₀ : T.Opens := T.irreducibleComponentOpen (irreducibleComponent η)
  have hηU₀ : η ∈ U₀ := by
    show η ∈ (⋃₀ (irreducibleComponents T \ {irreducibleComponent η}))ᶜ
    rintro ⟨Z, ⟨hZ, hZne⟩, hηZ⟩
    exact hZne ((hcomp Z hZ hηZ).trans hZ₀eq.symm)
  have hξU₀ : ξ ∈ U₀ := hξη.mem_open U₀.2 hηU₀
  have hU₀Z₀ : (U₀ : Set T) ⊆ irreducibleComponent η := by
    rw [← closure_sUnion_irreducibleComponents_sdiff_singleton
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (irreducibleComponent η) hZ₀]
    exact subset_closure
  have hU₀irr : IsIrreducible (U₀ : Set T) :=
    ⟨⟨η, hηU₀⟩, hZ₀.1.2.open_subset U₀.2 hU₀Z₀⟩
  have : IrreducibleSpace U₀.toScheme := Subtype.irreducibleSpace hU₀irr
  have : IsIntegral U₀.toScheme :=
    (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨‹_›, inferInstance⟩
  have : W.IsSeparated := ⟨by rw [← terminal.comp_from w]; infer_instance⟩
  let Ugen : T.Opens := (pullback.fst t (specGenericFibreInclusion R K)).opensRange
  have hmemUgen : ∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ Ugen :=
    mem_opensRange_pullbackFst_of_ne_closedPoint t
  let D : U₀.toScheme.Opens := U₀.ι ⁻¹ᵁ Ugen
  have hξD : (⟨ξ, hξU₀⟩ : U₀.toScheme) ∈ D := by
    show U₀.ι.base ⟨ξ, hξU₀⟩ ∈ Ugen
    exact hmemUgen ξ hξt
  have hDdense : Dense (D : Set U₀.toScheme) := D.2.dense ⟨⟨ξ, hξU₀⟩, hξD⟩
  have hDrange : Set.range (D.ι ≫ U₀.ι).base ⊆
      Set.range (pullback.fst t (specGenericFibreInclusion R K)).base := by
    rintro _ ⟨z, rfl⟩
    rw [← Scheme.Hom.coe_opensRange]
    exact z.2
  let lD := IsOpenImmersion.lift (pullback.fst t (specGenericFibreInclusion R K)) (D.ι ≫ U₀.ι)
    hDrange
  let f₀ : U₀.toScheme.PartialMap W :=
    { domain := D
      dense_domain := hDdense
      hom := lD ≫ uK.1 ≫ pullback.fst w (specGenericFibreInclusion R K) }
  have hf₀' : f₀.hom ≫ w = (lD ≫ pullback.snd t (specGenericFibreInclusion R K)) ≫
      specGenericFibreInclusion R K := by
    show (lD ≫ uK.1 ≫ pullback.fst w (specGenericFibreInclusion R K)) ≫ w = _
    simp only [Category.assoc]
    rw [pullback.condition, reassoc_of% uK.2]
  have hf₀ : f₀.hom ≫ w = f₀.domain.ι ≫ (U₀.ι ≫ t) := by
    rw [hf₀', Category.assoc, ← pullback.condition, ← Category.assoc,
      IsOpenImmersion.lift_fac, Category.assoc]
  let η' : U₀.toScheme := ⟨η, hηU₀⟩
  have hιη : U₀.ι.base η' = η := rfl
  have hsmU : Smooth (U₀.ι ≫ t) := MorphismProperty.comp_mem @Smooth _ _ inferInstance inferInstance
  have hη's : (U₀.ι ≫ t).base η' = IsLocalRing.closedPoint R := by
    show t.base (U₀.ι.base η') = _
    rw [hιη, hηs]
  have hgen' : ∀ y : U₀.toScheme, y ⤳ η' →
      (U₀.ι ≫ t).base y = IsLocalRing.closedPoint R → y = η' := by
    intro y hy hys
    apply U₀.ι.isOpenEmbedding.injective
    rw [hιη]
    apply hgenη
    · rw [← hιη]; exact hy.map U₀.ι.base.hom.continuous
    · exact hys
  obtain ⟨hd', hdvr'⟩ := @AlgebraicGeometry.Smooth.isDiscreteValuationRing_stalk_of_forall_specializes
    R _ _ _ _ (U₀.ι ≫ t) hsmU η' hη's hgen'
  let O := U₀.toScheme.presheaf.stalk η'
  let φ := SmoothDvrStalk.stalkStructureMap R (U₀.ι ≫ t) η'
  let : Algebra R O := φ.hom.toAlgebra
  obtain ⟨hlh, hram⟩ := SmoothDvrStalk.stalk_isRamificationIndexOne R (U₀.ι ≫ t) η' hη's hgen' rfl
  have hφ : U₀.toScheme.fromSpecStalk η' ≫ U₀.ι ≫ t =
      Spec.map (CommRingCat.ofHom (algebraMap R O)) :=
    SmoothDvrStalk.fromSpecStalk_comp R (U₀.ι ≫ t) η'
  -- The rational map at the generic point lies over the generic point of the stalk.
  have hcomm : f₀.fromFunctionField ≫ w =
      Spec.map (CommRingCat.ofHom (algebraMap O U₀.toScheme.functionField)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R O)) := by
    rw [← hφ, ofHom_algebraMap_stalk_functionField]
    change (f₀.domain.fromSpecStalkOfMem (genericPoint U₀.toScheme) _ ≫ f₀.hom) ≫ w = _
    rw [Category.assoc, hf₀, ← Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
  -- Extend it to the spectrum of the stalk, which has ramification index one over `R`.
  obtain ⟨l, hl₁', hl₂'⟩ := hext O hram U₀.toScheme.functionField f₀.fromFunctionField hcomm
  have hl₂ : l ≫ w = U₀.toScheme.fromSpecStalk η' ≫ U₀.ι ≫ t := hl₂'.trans hφ.symm
  have hl₁ : Spec.map (U₀.toScheme.presheaf.stalkSpecializes
      ((genericPoint_spec U₀.toScheme).specializes trivial)) ≫ l = f₀.fromFunctionField := by
    rw [← ofHom_algebraMap_stalk_functionField]
    exact hl₁'
  have hmem : η' ∈ f₀.toRationalMap.domain :=
    mem_domain_toRationalMap_of_lift (U₀.ι ≫ t) w f₀ η' l hl₂ hl₁
  let g₀ : U₀.toScheme.PartialMap W := f₀.toRationalMap.toPartialMap
  have hle : D ≤ g₀.domain := f₀.le_domain_toRationalMap
  have hres : U₀.toScheme.homOfLE hle ≫ g₀.hom = f₀.hom := by
    have h := f₀.toPartialMap_toRationalMap_restrict
    rw [Scheme.PartialMap.restrict_hom] at h
    exact h
  have : IsDominant (U₀.toScheme.homOfLE hle) :=
    AlgebraicGeometry.Opens.isDominant_homOfLE hDdense hle
  have hg₀ : g₀.hom ≫ w = g₀.domain.ι ≫ U₀.ι ≫ t := by
    apply ext_of_isDominant (U₀.toScheme.homOfLE hle)
    rw [reassoc_of% hres, hf₀, Scheme.homOfLE_ι_assoc]
  let U : T.Opens := U₀.ι ''ᵁ g₀.domain
  have hηU : η ∈ U := ⟨η', hmem, rfl⟩
  have hgU : ((U₀.ι.isoImage g₀.domain).inv ≫ g₀.hom) ≫ w = U.ι ≫ t := by
    rw [Category.assoc, hg₀, Scheme.Hom.isoImage_inv_ι_assoc]
  refine ⟨U, hηU, ⟨(U₀.ι.isoImage g₀.domain).inv ≫ g₀.hom, hgU⟩, ?_⟩
  apply pullback.hom_ext
  · simp only [Category.assoc, genericFibreRestrict_coe_comp_fst]
    have hθrange : Set.range (pullback.fst (U.ι ≫ t) (specGenericFibreInclusion R K) ≫ U.ι).base ⊆
        Set.range (D.ι ≫ U₀.ι).base := by
      rintro _ ⟨z, rfl⟩
      have hz : (pullback.fst (U.ι ≫ t) (specGenericFibreInclusion R K)).base z ∈
          (pullback.fst (U.ι ≫ t) (specGenericFibreInclusion R K)).opensRange := ⟨z, rfl⟩
      rw [Scheme.Hom.opensRange_pullbackFst] at hz
      obtain ⟨x, hx, hxe⟩ := ((pullback.fst (U.ι ≫ t) (specGenericFibreInclusion R K)).base z).2
      have hxD : x ∈ D := by
        change U₀.ι.base x ∈ (pullback.fst t (specGenericFibreInclusion R K)).opensRange
        rw [Scheme.Hom.opensRange_pullbackFst]
        exact (congrArg (fun y : T => y ∈ t ⁻¹ᵁ (specGenericFibreInclusion R K).opensRange)
          hxe).mpr hz
      exact ⟨⟨x, hxD⟩, hxe⟩
    obtain ⟨θ, hθ⟩ : ∃ θ : pullback (U.ι ≫ t) (specGenericFibreInclusion R K) ⟶ D.toScheme,
        θ ≫ D.ι ≫ U₀.ι = pullback.fst (U.ι ≫ t) (specGenericFibreInclusion R K) ≫ U.ι :=
      ⟨IsOpenImmersion.lift (D.ι ≫ U₀.ι) _ hθrange, IsOpenImmersion.lift_fac _ _ _⟩
    have hA : pullback.fst (U.ι ≫ t) (specGenericFibreInclusion R K) ≫
        (U₀.ι.isoImage g₀.domain).inv = θ ≫ U₀.toScheme.homOfLE hle := by
      rw [← cancel_mono (g₀.domain.ι ≫ U₀.ι), Category.assoc, Scheme.Hom.isoImage_inv_ι,
        Category.assoc, Scheme.homOfLE_ι_assoc, hθ]
    rw [reassoc_of% hA, hres]
    show θ ≫ (lD ≫ uK.1 ≫ pullback.fst w (specGenericFibreInclusion R K)) =
      pullback.map (U.ι ≫ t) (specGenericFibreInclusion R K) t (specGenericFibreInclusion R K)
          U.ι (𝟙 _) (𝟙 _) (Category.comp_id _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
        uK.1 ≫ pullback.fst w (specGenericFibreInclusion R K)
    rw [← Category.assoc θ]
    congr 1
    rw [← cancel_mono (pullback.fst t (specGenericFibreInclusion R K)), Category.assoc,
      IsOpenImmersion.lift_fac, hθ]
    simp only [pullback.map, pullback.lift_fst]
  · simp only [Category.assoc, genericFibreRestrict_coe_comp_snd, pullback.map]
    rw [uK.2, pullback.lift_snd, Category.comp_id]

/-- Local extension at a generic point of the closed fibre of a smooth test scheme. -/
theorem exists_nhds_extension [LocallyOfFiniteType w] [IsSeparated w]
    (hext : RamificationIndexOnePointExtension R w)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t]
    (uK : SchemeHomOver (pullback.snd t (specGenericFibreInclusion R K))
      (pullback.snd w (specGenericFibreInclusion R K)))
    (η : T) (hηs : t.base η = IsLocalRing.closedPoint R)
    (hgenη : ∀ y : T, y ⤳ η → t.base y = IsLocalRing.closedPoint R → y = η) :
    ∃ (U : T.Opens) (_ : η ∈ U) (g : SchemeHomOver (U.ι ≫ t) w),
      (genericFibreRestrict R K w (U.ι ≫ t) g).1 =
        pullback.map (U.ι ≫ t) (specGenericFibreInclusion R K) t
          (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ uK.1 := by
  obtain ⟨_, ⟨T₀ : T.Opens, hT₀, rfl⟩, hηT₀, -⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ η) isOpen_univ
  have : IsAffine T₀.toScheme := hT₀
  let ι := specGenericFibreInclusion R K
  let t₀ := T₀.ι ≫ t
  have : Smooth t₀ := MorphismProperty.comp_mem @Smooth _ _ inferInstance inferInstance
  have : QuasiCompact t₀ := inferInstance
  let m₀ := pullback.map t₀ ι t ι T₀.ι (𝟙 _) (𝟙 _) (by simp [t₀]) (by simp)
  let uK₀ : SchemeHomOver (pullback.snd t₀ ι) (pullback.snd w ι) :=
    ⟨m₀ ≫ uK.1, by
      rw [Category.assoc, uK.2]
      exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)⟩
  let η₀ : T₀.toScheme := ⟨η, hηT₀⟩
  have hgen₀ : ∀ y : T₀.toScheme, y ⤳ η₀ → t₀.base y = IsLocalRing.closedPoint R → y = η₀ := by
    intro y hy hys
    apply T₀.ι.isOpenEmbedding.injective
    exact hgenη _ (hy.map T₀.ι.base.hom.continuous) hys
  obtain ⟨U, hηU, g, hg⟩ :=
    exists_nhds_extension_of_quasiCompact (K := K) hext t₀ uK₀ η₀ hηs hgen₀
  let U' : T.Opens := T₀.ι ''ᵁ U
  have hgw : ((T₀.ι.isoImage U).inv ≫ g.1) ≫ w = U'.ι ≫ t := by
    rw [Category.assoc, g.2, Scheme.Hom.isoImage_inv_ι_assoc]
  refine ⟨U', ⟨η₀, hηU, rfl⟩, ⟨(T₀.ι.isoImage U).inv ≫ g.1, hgw⟩, ?_⟩
  apply pullback.hom_ext
  · simp only [Category.assoc, genericFibreRestrict_coe_comp_fst]
    let m := pullback.map (U'.ι ≫ t) ι (U.ι ≫ t₀) ι (T₀.ι.isoImage U).inv (𝟙 _) (𝟙 _)
      (by simp [t₀, U']) (by simp)
    have hm : pullback.fst (U'.ι ≫ t) ι ≫ (T₀.ι.isoImage U).inv =
        m ≫ pullback.fst (U.ι ≫ t₀) ι := by
      simp [m, pullback.map]
    have key : m ≫ pullback.map (U.ι ≫ t₀) ι t₀ ι U.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ m₀ =
        pullback.map (U'.ι ≫ t) ι t ι U'.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) := by
      apply pullback.hom_ext
      · simp only [m, m₀, Category.assoc, pullback.map, pullback.lift_fst, pullback.lift_fst_assoc]
        rw [Scheme.Hom.isoImage_inv_ι]
      · simp [m, m₀, pullback.map]
    rw [reassoc_of% hm, ← genericFibreRestrict_coe_comp_fst (R := R) (K := K) w (U.ι ≫ t₀) g, hg]
    change m ≫ (pullback.map (U.ι ≫ t₀) ι t₀ ι U.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
        m₀ ≫ uK.1) ≫ pullback.fst w ι = _
    rw [← key]
    simp only [Category.assoc]
    rfl
  · simp only [Category.assoc, genericFibreRestrict_coe_comp_snd, pullback.map]
    rw [uK.2, pullback.lift_snd, Category.comp_id]

/-- A separated scheme `W` locally of finite type over a discrete valuation ring has the weak
Néron mapping property as soon as every point of `W` with values in the fraction field of a
discrete valuation ring of ramification index one, lying over its generic point, extends to a
point with values in that ring. -/
theorem weakNeronMappingProperty_of_pointExtension [LocallyOfFiniteType w]
    [IsSeparated w] (hext : RamificationIndexOnePointExtension R w) :
    WeakNeronMappingProperty R K w := by
  classical
  intro T t ht uK
  have hoi : IsOpenImmersion (specGenericFibreInclusion R K) :=
    isOpenImmersion_spec_fractionRing_of_dvr R K
  let Ts := {x : T // t.base x = IsLocalRing.closedPoint R}
  have hS : IsClosed {y : T | t.base y = IsLocalRing.closedPoint R} :=
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
      (IsLocalRing.maximalIdeal.isMaximal R)).preimage t.base.hom.continuous
  have : QuasiSober Ts := hS.isClosedEmbedding_subtypeVal.quasiSober
  let ι := Option (irreducibleComponents Ts)
  have hZirr : ∀ Z : irreducibleComponents Ts, IsIrreducible (Z.1 : Set Ts) := fun Z => Z.2.1
  have hZcl : ∀ Z : irreducibleComponents Ts, IsClosed (Z.1 : Set Ts) := fun Z =>
    isClosed_of_mem_irreducibleComponents _ Z.2
  let ηZ : irreducibleComponents Ts → Ts := fun Z => (hZirr Z).genericPoint
  have hηZ : ∀ Z, IsGenericPoint (ηZ Z) (Z.1 : Set Ts) := fun Z =>
    (hZirr Z).isGenericPoint_genericPoint (hZcl Z)
  have hgenZ : ∀ Z : irreducibleComponents Ts, ∀ y : T, y ⤳ (ηZ Z).1 →
      t.base y = IsLocalRing.closedPoint R → y = (ηZ Z).1 := by
    intro Z y hy hys
    let y' : Ts := ⟨y, hys⟩
    have hy' : y' ⤳ ηZ Z := Topology.IsInducing.subtypeVal.specializes_iff.mp hy
    have h1 : (Z.1 : Set Ts) ⊆ closure {y'} := by
      rw [← (hηZ Z).def]
      exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hy'))
        isClosed_closure
    have h2 : closure {y'} ⊆ (Z.1 : Set Ts) := Z.2.2 isIrreducible_singleton.closure h1
    have h3 : IsGenericPoint y' (Z.1 : Set Ts) := isGenericPoint_def.mpr (h2.antisymm h1)
    exact congrArg Subtype.val (h3.eq (hηZ Z))
  choose U_ hηU g_ hg_ using fun Z : irreducibleComponents Ts =>
    exists_nhds_extension (K := K) hext t uK (ηZ Z).1 (ηZ Z).2 (hgenZ Z)
  let Ugen : T.Opens := (pullback.fst t (specGenericFibreInclusion R K)).opensRange
  let ggen : SchemeHomOver (Ugen.ι ≫ t) w :=
    ⟨(Scheme.Hom.isoOpensRange (pullback.fst t (specGenericFibreInclusion R K))).inv ≫ uK.1 ≫
        pullback.fst w (specGenericFibreInclusion R K), by
      simp only [Category.assoc]
      rw [pullback.condition, reassoc_of% uK.2, ← pullback.condition,
        Scheme.Hom.isoOpensRange_inv_comp_assoc]⟩
  let U : ι → T.Opens := fun i => i.elim Ugen U_
  let g : ∀ i : ι, SchemeHomOver ((U i).ι ≫ t) w := fun i =>
    match i with
    | none => ggen
    | some Z => g_ Z
  let V : T.Opens := ⨆ i, U i
  have hgU : ∀ i, pullback.fst ((U i).ι ≫ t) (specGenericFibreInclusion R K) ≫ (g i).1 =
      pullback.map ((U i).ι ≫ t) (specGenericFibreInclusion R K) t
        (specGenericFibreInclusion R K) (U i).ι (𝟙 _) (𝟙 _) (Category.comp_id _)
        ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ uK.1 ≫
        pullback.fst w (specGenericFibreInclusion R K) := by
    intro i
    cases i with
    | none =>
      have hnone : pullback.fst (Ugen.ι ≫ t) (specGenericFibreInclusion R K) ≫
          (Scheme.Hom.isoOpensRange (pullback.fst t (specGenericFibreInclusion R K))).inv =
          pullback.map (Ugen.ι ≫ t) (specGenericFibreInclusion R K) t
            (specGenericFibreInclusion R K) Ugen.ι (𝟙 _) (𝟙 _) (Category.comp_id _)
            ((Category.comp_id _).trans (Category.id_comp _).symm) := by
        rw [← cancel_mono (pullback.fst t (specGenericFibreInclusion R K))]
        simp only [Category.assoc, pullback.map, pullback.lift_fst]
        rw [Scheme.Hom.isoOpensRange_inv_comp]
      show pullback.fst (Ugen.ι ≫ t) (specGenericFibreInclusion R K) ≫
          ((Scheme.Hom.isoOpensRange (pullback.fst t (specGenericFibreInclusion R K))).inv ≫
            uK.1 ≫ pullback.fst w (specGenericFibreInclusion R K)) = _
      rw [reassoc_of% hnone]
      rfl
    | some Z =>
      show pullback.fst ((U_ Z).ι ≫ t) (specGenericFibreInclusion R K) ≫ (g_ Z).1 =
        pullback.map ((U_ Z).ι ≫ t) (specGenericFibreInclusion R K) t
          (specGenericFibreInclusion R K) (U_ Z).ι (𝟙 _) (𝟙 _) (Category.comp_id _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ uK.1 ≫
          pullback.fst w (specGenericFibreInclusion R K)
      rw [← genericFibreRestrict_coe_comp_fst (R := R) (K := K) w ((U_ Z).ι ≫ t) (g_ Z), hg_ Z,
        Category.assoc]
  let 𝒰 := Scheme.Opens.iSupOpenCover U
  have hUι : ∀ k, 𝒰.f k ≫ (⨆ i, U i).ι = (U k).ι := fun k => Scheme.homOfLE_ι T (le_iSup U k)
  have hcompat : ∀ i j : ι, pullback.fst (𝒰.f i) (𝒰.f j) ≫ (g i).1 =
      pullback.snd (𝒰.f i) (𝒰.f j) ≫ (g j).1 := by
    intro i j
    let p : pullback (𝒰.f i) (𝒰.f j) ⟶ Spec (CommRingCat.of R) :=
      pullback.fst (𝒰.f i) (𝒰.f j) ≫ (U i).ι ≫ t
    have h12 : pullback.fst (𝒰.f i) (𝒰.f j) ≫ (U i).ι =
        pullback.snd (𝒰.f i) (𝒰.f j) ≫ (U j).ι := by
      rw [← hUι i, ← hUι j, pullback.condition_assoc]
    have hp₂ : pullback.snd (𝒰.f i) (𝒰.f j) ≫ (U j).ι ≫ t = p := by
      rw [← reassoc_of% h12]
    have hsm1 : Smooth (pullback.fst (𝒰.f i) (𝒰.f j)) := inferInstance
    have hsm0 : Smooth (U i).ι := inferInstance
    have hsm2 : Smooth ((U i).ι ≫ t) := MorphismProperty.comp_mem @Smooth _ _ hsm0 ht
    have : Smooth p := MorphismProperty.comp_mem @Smooth _ _ hsm1 hsm2
    have : Flat p := inferInstance
    let a : SchemeHomOver p w := ⟨pullback.fst _ _ ≫ (g i).1, by
      rw [Category.assoc]; exact congrArg (fun h => pullback.fst (𝒰.f i) (𝒰.f j) ≫ h) (g i).2⟩
    let b : SchemeHomOver p w := ⟨pullback.snd _ _ ≫ (g j).1, by
      rw [Category.assoc]
      exact (congrArg (fun h => pullback.snd (𝒰.f i) (𝒰.f j) ≫ h) (g j).2).trans hp₂⟩
    suffices hab : a = b from congrArg Subtype.val hab
    apply NeronModelInfra.genericFibreRestrict_injective_of_flat_of_isSeparated R K w p
    apply Subtype.ext
    apply pullback.hom_ext
    · simp only [genericFibreRestrict_coe_comp_fst]
      have key : ∀ (k : ι) (q : pullback (𝒰.f i) (𝒰.f j) ⟶ (U k).toScheme)
          (hq : q ≫ (U k).ι ≫ t = p),
          pullback.fst p (specGenericFibreInclusion R K) ≫ q ≫ (g k).1 =
            pullback.lift (pullback.fst p (specGenericFibreInclusion R K) ≫ q ≫ (U k).ι)
              (pullback.snd p (specGenericFibreInclusion R K))
              (by rw [Category.assoc, Category.assoc, hq, pullback.condition]) ≫ uK.1 ≫
              pullback.fst w (specGenericFibreInclusion R K) := by
        intro k q hq
        have hm : pullback.fst p (specGenericFibreInclusion R K) ≫ q =
            pullback.map p (specGenericFibreInclusion R K) ((U k).ι ≫ t)
              (specGenericFibreInclusion R K) q (𝟙 _) (𝟙 _)
              (by rw [Category.comp_id, hq]) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              pullback.fst ((U k).ι ≫ t) (specGenericFibreInclusion R K) := by
          simp only [pullback.map, pullback.lift_fst]
        rw [← Category.assoc (pullback.fst p (specGenericFibreInclusion R K)), hm, Category.assoc,
          hgU k]
        simp only [← Category.assoc]
        congr 2
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.map, pullback.lift_fst, pullback.lift_fst_assoc]
        · simp only [Category.assoc, pullback.map, pullback.lift_snd, Category.comp_id]
      change pullback.fst p (specGenericFibreInclusion R K) ≫ pullback.fst (𝒰.f i) (𝒰.f j) ≫
          (g i).1 =
        pullback.fst p (specGenericFibreInclusion R K) ≫ pullback.snd (𝒰.f i) (𝒰.f j) ≫ (g j).1
      refine (key i (pullback.fst _ _) rfl).trans ?_
      refine Eq.trans ?_ (key j (pullback.snd _ _) hp₂).symm
      have h12' : pullback.fst p (specGenericFibreInclusion R K) ≫ pullback.fst (𝒰.f i) (𝒰.f j) ≫
          (U i).ι = pullback.fst p (specGenericFibreInclusion R K) ≫
            pullback.snd (𝒰.f i) (𝒰.f j) ≫ (U j).ι := by rw [h12]
      congr 2
    · simp only [genericFibreRestrict_coe_comp_snd]
  let v : V.toScheme ⟶ W := 𝒰.glueMorphisms (fun i => (g i).1) hcompat
  have hv : ∀ i, 𝒰.f i ≫ v = (g i).1 := fun i => 𝒰.ι_glueMorphisms _ _ i
  have hvw : v ≫ w = V.ι ≫ t := by
    apply 𝒰.hom_ext
    intro i
    rw [reassoc_of% (hv i)]
    refine ((g i).2).trans ?_
    change (U i).ι ≫ t = T.homOfLE (le_iSup U i) ≫ (⨆ i, U i).ι ≫ t
    rw [Scheme.homOfLE_ι_assoc]
  refine ⟨V, ⟨v, hvw⟩, ?_, ?_, ?_⟩
  · intro x hx
    have : x ∈ U none := mem_opensRange_pullbackFst_of_ne_closedPoint t x hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨none, this⟩
  · intro Z hZ
    exact ⟨ηZ ⟨Z, hZ⟩, (hηZ ⟨Z, hZ⟩).mem,
      TopologicalSpace.Opens.mem_iSup.mpr ⟨some ⟨Z, hZ⟩, hηU ⟨Z, hZ⟩⟩⟩
  · apply pullback.hom_ext
    · simp only [Category.assoc, genericFibreRestrict_coe_comp_fst]
      have hrange : Set.range (pullback.fst (V.ι ≫ t) (specGenericFibreInclusion R K)).base ⊆
          Set.range (𝒰.f none).base := by
        rintro _ ⟨z, rfl⟩
        have hz : (pullback.fst (V.ι ≫ t) (specGenericFibreInclusion R K)).base z ∈
            Set.range (pullback.fst (V.ι ≫ t) (specGenericFibreInclusion R K)).base :=
          ⟨z, rfl⟩
        rw [IsOpenImmersion.range_pullbackFst] at hz
        have h1 : Set.range (𝒰.f none).base = ((V.ι ⁻¹ᵁ (U none) : V.toScheme.Opens) : Set V) := by
          change Set.range (T.homOfLE (le_iSup U none)).base = _
          rw [← Scheme.Hom.coe_opensRange, Scheme.opensRange_homOfLE]
        rw [h1]
        change V.ι.base ((pullback.fst (V.ι ≫ t) (specGenericFibreInclusion R K)).base z) ∈
          (pullback.fst t (specGenericFibreInclusion R K)).opensRange
        rw [Scheme.Hom.opensRange_pullbackFst]
        exact hz
      let l := IsOpenImmersion.lift (𝒰.f none)
        (pullback.fst (V.ι ≫ t) (specGenericFibreInclusion R K)) hrange
      have hl : l ≫ 𝒰.f none = pullback.fst (V.ι ≫ t) (specGenericFibreInclusion R K) :=
        IsOpenImmersion.lift_fac _ _ _
      have hkey : l ≫ (Scheme.Hom.isoOpensRange
          (pullback.fst t (specGenericFibreInclusion R K))).inv =
          pullback.map (V.ι ≫ t) (specGenericFibreInclusion R K) t
            (specGenericFibreInclusion R K) V.ι (𝟙 _) (𝟙 _) (Category.comp_id _)
            ((Category.comp_id _).trans (Category.id_comp _).symm) := by
        rw [← cancel_mono (pullback.fst t (specGenericFibreInclusion R K))]
        simp only [Category.assoc, pullback.map, pullback.lift_fst]
        rw [← hl, Category.assoc]
        congr 1
        simp only [𝒰, Scheme.Opens.iSupOpenCover, V, Scheme.homOfLE_ι]
        exact Scheme.Hom.isoOpensRange_inv_comp _
      rw [← hl, Category.assoc, hv none]
      change l ≫ ((Scheme.Hom.isoOpensRange (pullback.fst t (specGenericFibreInclusion R K))).inv ≫
        uK.1 ≫ pullback.fst w (specGenericFibreInclusion R K)) = _
      rw [reassoc_of% hkey]
    · simp only [Category.assoc, genericFibreRestrict_coe_comp_snd, pullback.map]
      rw [uK.2, pullback.lift_snd, Category.comp_id]


/-- A smooth separated scheme over a discrete valuation ring with a relative group law and the
weak Néron mapping property has the Néron mapping property. Restriction to generic fibres is
injective on morphisms from smooth schemes because the test scheme is flat and the target is
separated. Surjectivity follows by applying Weil's extension theorem for group laws to the
morphism given on an open subscheme by the weak Néron mapping property. -/
theorem neronUniqueExtension_of_weakNeronMappingProperty {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} (G : GoodReductionJacobian.RelativeGroupLaw R f)
    [Smooth f] [IsSeparated f] (hwk : WeakNeronMappingProperty R K f) :
    NeronUniqueExtension R K f := by
  intro T t ht
  refine ⟨genericFibreRestrict_injective_of_flat_of_isSeparated R K f t, fun uK => ?_⟩
  obtain ⟨V, v, hVη, hVs, hcompat⟩ := hwk T t ht uK
  obtain ⟨Wd, d, hd⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_opens_diagonal_difference_extension R G t V
      hVη hVs v
  obtain ⟨φ, hφ⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_extension_of_diagonal_difference_extension R G
      t V hVη hVs v Wd d hd
  refine ⟨φ, ?_⟩
  have hrange : Set.range (pullback.fst t (specGenericFibreInclusion R K)).base ⊆
      Set.range V.ι.base := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    apply hVη
    have hc : (pullback.fst t (specGenericFibreInclusion R K) ≫ t).base p =
        (pullback.snd t (specGenericFibreInclusion R K) ≫ specGenericFibreInclusion R K).base p := by
      rw [pullback.condition]
    simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply] at hc
    rw [hc]
    exact P2MW.S_GoodReductionJacobian_AbelianSchemePropertyBundle_genericFibreRestrict_surjective_of_quasiCompact.NGlue.specGenericFibreInclusion_base_ne_closedPoint
      R K _
  let l : pullback t (specGenericFibreInclusion R K) ⟶ (V : Scheme.{u}) :=
    IsOpenImmersion.lift V.ι (pullback.fst t (specGenericFibreInclusion R K)) hrange
  have hl : l ≫ V.ι = pullback.fst t (specGenericFibreInclusion R K) :=
    IsOpenImmersion.lift_fac _ _ _
  let n : pullback t (specGenericFibreInclusion R K) ⟶
      pullback (V.ι ≫ t) (specGenericFibreInclusion R K) :=
    pullback.lift l (pullback.snd t (specGenericFibreInclusion R K))
      (by rw [← Category.assoc, hl, pullback.condition])
  let m : pullback (V.ι ≫ t) (specGenericFibreInclusion R K) ⟶
      pullback t (specGenericFibreInclusion R K) :=
    pullback.map (V.ι ≫ t) (specGenericFibreInclusion R K) t (specGenericFibreInclusion R K) V.ι
      (𝟙 _) (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hnm : n ≫ m = 𝟙 _ := by
    apply pullback.hom_ext
    · simp only [m, n, Category.assoc, pullback.lift_fst, Category.id_comp,
        pullback.lift_fst_assoc, hl]
    · simp only [m, n, Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  have hmφ : m ≫ (genericFibreRestrict R K f t φ).1 =
      (genericFibreRestrict R K f (V.ι ≫ t) v).1 := by
    apply pullback.hom_ext
    · rw [Category.assoc, genericFibreRestrict_coe_comp_fst, genericFibreRestrict_coe_comp_fst,
        ← hφ]
      simp only [m, pullback.lift_fst_assoc, Category.assoc]
    · rw [Category.assoc, genericFibreRestrict_coe_comp_snd, genericFibreRestrict_coe_comp_snd]
      simp only [m, pullback.lift_snd, Category.comp_id]
  apply Subtype.ext
  calc (genericFibreRestrict R K f t φ).1
      = (n ≫ m) ≫ (genericFibreRestrict R K f t φ).1 := by rw [hnm, Category.id_comp]
    _ = n ≫ (genericFibreRestrict R K f (V.ι ≫ t) v).1 := by rw [Category.assoc, hmφ]
    _ = (n ≫ m) ≫ uK.1 := by rw [hcompat, Category.assoc]
    _ = uK.1 := by rw [hnm, Category.id_comp]

end Langlands.AbelianScheme.WeakNeronPointExtension
