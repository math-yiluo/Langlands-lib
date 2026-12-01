import Langlands.Geometry.Building.DepthZero.RankOneVertexQuotientOrder
import Langlands.GroupScheme.Lie.DynamicPointCount
import Langlands.GroupScheme.Rational.ReductiveParabolicContraction
import Langlands.GroupScheme.Rational.MinimalParabolicCompatibleRefinement
import Langlands.GroupScheme.Reductive.UnipotentRadicalExistenceProof

/-! # Dynamic subgroups of the reductive quotient at a vertex, relative rank one

For KP building data satisfying the group axioms and a cocharacter `χ` of the reductive quotient
`Ḡ_x` at a facet `x`, some facet incident to `x` has positive subgroup the reduction preimage of
`U(χ)(𝓀)` and fixer reducing into `P(χ)(𝓀)` (`exists_incident_dynamic`). In relative rank one,
at a vertex `y` with `c` chambers through it, this gives `c - 1 ≤ #U(χ)(𝓀)` and
`#Ḡ_C(𝓀) ≤ #Z(χ)(𝓀)` for some chamber `C` (`exists_chamber_card_unipotent_card_levi`), and hence
the Lie dimension bound `2 m + 2 ≤ dim Ḡ_x` when `c = q ^ m + 1`, every chamber quotient has more
than `q - 1` points and a one-dimensional split torus of `Ḡ_x` has roots `±α`
(`add_le_lieDimension_reductiveQuotient`).
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Pointwise
open Langlands.GroupScheme Langlands.BruhatTits.IntegralModels Langlands.BruhatTits.MaximalProP
open Langlands.Group Langlands.Group.TitsSystem Langlands.Group.RelativeWeyl

namespace Langlands.Geometry.Building.KPBuildingDatum

/-- For a surjective homomorphism `f`, the kernel has index `#K` in the preimage of `K`. -/
theorem relIndex_ker_comap_of_surjective {I H : Type*} [Group I] [Group H] (f : I →* H)
    (hf : Function.Surjective f) (K : Subgroup H) :
    f.ker.relIndex (K.comap f) = Nat.card K := by
  rw [← MonoidHom.comap_bot, Subgroup.relIndex_comap,
    Subgroup.map_comap_eq_self_of_surjective hf, Subgroup.relIndex_bot_left]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {D : KPBuildingDatum G}

/-- The positive subgroup `P_{x,0+}` has index `#K` in the reduction preimage of a subgroup `K`
of `Ḡ_x(𝓀)`. -/
theorem relIndex_facetPositiveSubgroup_reductionPreimage (hD : D.SatisfiesGroupAxioms)
    (x : BuildingFacet D.base.toValuationBuildingData)
    (K : Subgroup (rationalPoints (D.quotients.quotient x).quotient)) :
    (facetPositiveSubgroup D x).relIndex
        ((K.comap (D.quotients.quotient x).parahoricReduction).map
          (D.models.facetModels.model x).neutral.integralPoints.subtype) = Nat.card K := by
  let : HenselianLocalRing 𝒪[F] := henselianLocalRing_integer
  obtain ⟨hrad, hquot, -⟩ := hD.reductiveQuotients.facets.reductive_quotients x
  have hker := (D.quotients.quotient x).ker_parahoricReduction hquot
  have hsurj := (D.quotients.quotient x).parahoricReduction_surjective hrad hquot
  have hle : facetPositiveSubgroup D x ≤ (D.models.facetModels.model x).neutral.integralPoints :=
    (D.quotients.quotient x).positivePoints_le_integralPoints
  have hmap : facetPositiveSubgroup D x = ((D.quotients.quotient x).parahoricReduction.ker).map
      (D.models.facetModels.model x).neutral.integralPoints.subtype := by
    rw [hker, Subgroup.subgroupOf_map_subtype]
    exact (inf_of_le_left hle).symm
  rw [hmap, Subgroup.relIndex_map_map_of_injective _ _ (Subgroup.subtype_injective _),
    relIndex_ker_comap_of_surjective _ hsurj]

/-- **The facet of a dynamic parabolic.** For a cocharacter `χ` of the reductive quotient
`Ḡ_x`, some facet `F'` incident to `x` has positive subgroup the reduction preimage of
`U(χ)(𝓀)`, and its fixer reduces into `P(χ)(𝓀)`. -/
theorem exists_incident_dynamic (hD : D.SatisfiesGroupAxioms)
    (x : BuildingFacet D.base.toValuationBuildingData)
    (χ : (Gm (Spec (CommRingCat.of 𝓀[F]))).toGrp ⟶ (D.quotients.quotient x).quotient) :
    ∃ F' : IncidentFacets D.base.toValuationBuildingData x,
      facetPositiveSubgroup D F'.val =
          ((RationalPoint.unipotent χ).comap (D.quotients.quotient x).parahoricReduction).map
            (D.models.facetModels.model x).neutral.integralPoints.subtype ∧
        facetZeroFixer D F'.val ≤
          ((RationalPoint.parabolic χ).comap (D.quotients.quotient x).parahoricReduction).map
            (D.models.facetModels.model x).neutral.integralPoints.subtype := by
  let Q := D.quotients.quotient x
  obtain ⟨hrad, hquot, hred⟩ := hD.reductiveQuotients.facets.reductive_quotients x
  have : IsAffine Q.quotient.X.left := isAffine_of_isAffineHom Q.quotient.X.hom
  have : Smooth Q.quotient.X.hom := hred.smooth
  have : ConnectedSpace Q.quotient.X.left := hred.connectedSpace
  let p := Dynamic.Affine.parabolicHom χ
  have hP : (Dynamic.parabolic χ).IsRepresentedBy p := Dynamic.Affine.isRepresentedBy_parabolicHom χ
  have hPc : IsClosedSubgroup p := Dynamic.Affine.isClosedSubgroup_parabolicHom χ
  have hPa : IsAffineHom (Dynamic.Affine.parabolicScheme χ).X.hom := hPc.isAffineHom
  have hPs : Smooth (Dynamic.Affine.parabolicScheme χ).X.hom := (dynamicSmooth _ _ χ _ _).1 hP
  have hPconn : ConnectedSpace (Dynamic.Affine.parabolicScheme χ).X.left :=
    DynamicConnected.connectedSpace_of_isRepresentedBy_parabolic _ χ hP
  obtain ⟨U, r, hr⟩ := @unipotentRadicalExistence 𝓀[F] _ (Dynamic.Affine.parabolicScheme χ)
    hPs hPa hPconn
  have hrange : SubgroupFunctor.range (r ≫ p) = Dynamic.unipotent χ :=
    Dynamic.range_comp_radical_eq_unipotent_of_reductive hred χ p hP r hr
  obtain ⟨F', hF'⟩ := (hD.reductiveQuotients.facets.parabolic_order x).surjective
    (Dynamic.parabolic χ) (isParabolicFunctor_dynamic hred χ)
  let φ := D.models.facetModels.morphism x F'.val F'.property
  let i' := φ.reductiveImageInclusion Q
  have hci : SubgroupFunctor.range i' = Dynamic.parabolic χ := hF'
  have : Mono i'.hom.hom := inferInstanceAs (Mono (SchematicImage.inclusionOver _))
  let hr' : (Dynamic.parabolic χ).IsRepresentedBy i' := ⟨inferInstance, hci⟩
  let e : Dynamic.Affine.parabolicScheme χ ≅ φ.reductiveImage Q := hP.isoOfIsRepresentedBy hr'
  have he : e.hom ≫ i' = p := hP.isoOfIsRepresentedBy_hom_comp hr'
  have hU : RationalPoint.unipotent χ = (rationalPoints.map (r ≫ p)).range := by
    rw [← SubgroupFunctor.rationalPoints_range, hrange]
  have hcomp : (r ≫ e.hom) ≫ (D.models.facetModels.morphism x F'.val F'.property).reductiveImageInclusion
      (D.quotients.quotient x) = r ≫ p := by
    rw [Category.assoc]
    exact congrArg (r ≫ ·) he
  have hlift := facetReductiveImage_radicalPreimage hD x F'.val F'.property U (r ≫ e.hom)
    (hr.comp_iso e)
  rw [hcomp, ← hU] at hlift
  refine ⟨F', hlift.symm, ?_⟩
  -- the fixer of `F'` reduces into the points of the image of `F'`
  let Ma := D.models.facetModels.model x
  let Mb := D.models.facetModels.model F'.val
  have hfix : facetZeroFixer D F'.val = Mb.neutral.integralPoints :=
    (hD.bruhatTitsGroupSchemes.neutral_points (BuildingModelIndex.ofFacet F'.val)).symm
  rw [hfix]
  rintro g ⟨s, rfl⟩
  refine ⟨Ma.neutralSectionsEquiv (rationalPoints.map φ.neutral.hom s), ?_, ?_⟩
  · change Q.parahoricReduction _ ∈ (Dynamic.parabolic χ).carrier _
    rw [← hci, SpecialFibreQuotientData.parahoricReduction_neutralSectionsEquiv]
    refine ⟨rationalPoints.map (SchematicImage.projection (φ.neutralSpecialFibreMap ≫ Q.projection))
      (Mb.neutral.reduction s), ?_⟩
    change (Mb.neutral.reduction s ≫ (SchematicImage.projection
      (φ.neutralSpecialFibreMap ≫ Q.projection)).hom.hom) ≫ i'.hom.hom =
        Q.projectionPoints (Ma.neutral.reduction (rationalPoints.map φ.neutral.hom s))
    rw [φ.neutral_reduction_naturality s, Category.assoc, ← Grp.comp_hom_hom,
      SchematicImage.projection_inclusion, Grp.comp_hom_hom, ← Category.assoc]
    rfl
  · exact φ.neutral_integralPointMap s

/-- **Chambers through a vertex bound a positive index.** Let `y` be a vertex of the building of
`D`, `x` the facet containing it, `C` a chamber whose closure contains `y`, and `c` the number of
chambers whose closure contains `y`. If the affine roots have a rank-one chart and
`G(F)_{x,0+}` has finite index in `G(F)_{C,0+}`, then `c - 1 ≤ [G(F)_{C,0+} : G(F)_{x,0+}]`. -/
theorem ncard_chambersThrough_sub_one_le (hD : D.SatisfiesGroupAxioms)
    (T : AffineRootSystem.RankOneChart D.base.affineRoots)
    (x C : BuildingFacet D.base.toValuationBuildingData) (y : D.base.ReducedBuilding)
    (hyv : D.base.IsVertex y) (hyx : y ∈ x.val) (hC : D.base.IsChamber C.val)
    (hyC : y ∈ D.base.buildingFacetClosure C)
    (h0 : (facetPositiveSubgroup D x).relIndex (facetPositiveSubgroup D C) ≠ 0) :
    (D.base.chambersThrough y).ncard - 1 ≤
      (facetPositiveSubgroup D x).relIndex (facetPositiveSubgroup D C) := by
  classical
  unfold ValuationBuildingData.chambersThrough
  have hA := hD.affineRootSystem.apartmentAxioms
  obtain ⟨g, Ca, hCaC, hCval⟩ := id hC
  obtain ⟨z, hz0, hzf⟩ := id hCaC
  have hz := (T.forall_apply_ne_zero_iff z).1 hz0
  have hCa : Ca = T.coord ⁻¹' Set.Ioo (⌊T.coord z⌋ : ℝ) (⌊T.coord z⌋ + 1) := by
    rw [← hzf]; ext w; rw [T.mem_facet_iff hz]; rfl
  have hC₀ch : D.base.IsChamber (ParahoricBuildingData.chamberFacet hCaC.isFacet).val :=
    isChamber_chamberFacet hCaC
  have hCC₀ : C = D.base.toValuationBuildingData.facetTranslateEquiv g
      (ParahoricBuildingData.chamberFacet hCaC.isFacet) := by
    apply Subtype.ext
    rw [D.base.toValuationBuildingData.facetTranslateEquiv_val, hCval]
    change _ = (g • ·) '' (D.base.apartmentMap '' Ca)
    rw [Set.image_image]
  -- the vertex `y` is `g • v` for a vertex `v` of the apartment chamber `Ca`
  have hyvert : y ∈ D.base.buildingFacetVertices C := ⟨hyC, hyv⟩
  rw [D.base.buildingFacetVertices_eq_image hA D.base.apartmentMap_injective' C g z
    (by rw [hCval, hzf]; rfl)] at hyvert
  obtain ⟨v, ⟨hvcl, hvv⟩, hvy⟩ := hyvert
  change g • D.base.apartmentMap v = y at hvy
  obtain ⟨j, hj⟩ := (T.isVertex_iff v).1 hvv
  have hvk : T.coord v = (⌊T.coord z⌋ : ℝ) ∨ T.coord v = (⌊T.coord z⌋ : ℝ) + 1 := by
    obtain ⟨h1, h2⟩ := (T.mem_facetClosure_iff hz v).1 hvcl
    rw [hj] at h1 h2 ⊢
    have h1' : ⌊T.coord z⌋ ≤ j := by exact_mod_cast h1
    have h2' : j ≤ ⌊T.coord z⌋ + 1 := by exact_mod_cast h2
    rcases (show j = ⌊T.coord z⌋ ∨ j = ⌊T.coord z⌋ + 1 by omega) with rfl | rfl
    · exact Or.inl rfl
    · right; push_cast; rfl
  obtain ⟨W, _, π, Sgen, hT⟩ := hD.titsSystem Ca hCaC
  obtain ⟨-, -, Ca', hCa'C, -, hvcl', hidx⟩ :=
    hT.exists_second_chamber_apartment_vertex hA T hCa hvk
  set C₀ := ParahoricBuildingData.chamberFacet hCaC.isFacet with hC₀
  set C₁ := ParahoricBuildingData.chamberFacet hCa'C.isFacet with hC₁
  have hfix₀ : D.base.zeroStabilizer (D.base.apartmentMap '' Ca) = facetZeroFixer D C₀ :=
    zeroStabilizer_eq_chamberFacetZeroFixer hD hCaC
  have hfix₁ : D.base.zeroStabilizer (D.base.apartmentMap '' Ca') = facetZeroFixer D C₁ :=
    zeroStabilizer_eq_chamberFacetZeroFixer hD hCa'C
  have hyx' : D.base.buildingFacetAt y = x := (D.base.buildingFacetAt_eq_iff_mem hA y x).2 hyx
  -- the second chamber `C' = g • C₁`
  set C' := D.base.toValuationBuildingData.facetTranslateEquiv g C₁ with hC'
  have hyC' : y ∈ D.base.buildingFacetClosure C' := by
    rw [← hvy]
    exact (ValuationBuildingData.smul_mem_buildingFacetClosure_translateFacet_iff g C₁ _).2 hvcl'
  have hPC' : facetZeroFixer D C' = conjugateSubgroup g (facetZeroFixer D C₁) :=
    facetZeroFixer_translateFacet g C₁
  have hPCp : facetPositiveSubgroup D C = conjugateSubgroup g (facetPositiveSubgroup D C₀) := by
    rw [hCC₀]; exact facetPositiveSubgroup_translateFacet hD g C₀ hC₀ch
  -- `d = [P_{C₀} : P_{C₀} ∩ P_{C₁}]`, read at `C` and `C'`
  set d := (facetZeroFixer D C₁).relIndex (facetZeroFixer D C₀) with hd
  have hd' : (facetZeroFixer D C').relIndex (facetPositiveSubgroup D C) = d := by
    rw [hd, relIndex_chamberFixer_eq_relIndex_positive hD hCaC hCa'C, hPC', hPCp,
      relIndex_conjugateSubgroup]
  -- `P_{x,0+} ⊆ P_{C,0+} ∩ P_{C'}`
  have hxC : FacetPrecedes D.base.toValuationBuildingData x C := by
    rw [← hyx']; exact (D.base.mem_buildingFacetClosure_iff_facetPrecedes hA C y).1 hyC
  have hxC' : FacetPrecedes D.base.toValuationBuildingData x C' := by
    rw [← hyx']; exact (D.base.mem_buildingFacetClosure_iff_facetPrecedes hA C' y).1 hyC'
  have hle : facetPositiveSubgroup D x ≤ facetPositiveSubgroup D C ⊓ facetZeroFixer D C' :=
    le_inf (facetPositiveSubgroup_le_of_precedes D x hD C hxC)
      ((facetPositiveSubgroup_le_of_precedes D x hD C' hxC').trans
        (facetPositiveSubgroup_le_facetZeroFixer D C' hD))
  have hdvd : d ∣ (facetPositiveSubgroup D x).relIndex (facetPositiveSubgroup D C) := by
    rw [← hd', ← Subgroup.inf_relIndex_left]
    exact Subgroup.relIndex_dvd_of_le_left _ hle
  have hd0 : d ≠ 0 := by
    rintro h
    rw [h] at hdvd
    exact h0 (zero_dvd_iff.mp hdvd)
  have hcd : {C' : BuildingFacet D.base.toValuationBuildingData |
      D.base.IsChamber C'.val ∧ y ∈ D.base.buildingFacetClosure C'}.ncard = d + 1 := by
    rw [← hvy, ValuationBuildingData.ncard_chambers_smul]
    have := hidx (by rw [hfix₀, hfix₁]; exact hd0)
    rw [this, hfix₀, hfix₁]
  rw [hcd, Nat.add_sub_cancel]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd

/-- In relative rank one, a facet strictly above the facet of a vertex is a chamber. -/
theorem isChamber_of_facetPrecedes (T : AffineRootSystem.RankOneChart D.base.affineRoots)
    (x F' : BuildingFacet D.base.toValuationBuildingData)
    (h : FacetPrecedes D.base.toValuationBuildingData x F') (hne : x ≠ F') :
    D.base.IsChamber F'.val := by
  obtain ⟨g, Fa, Fa', ⟨⟨u, rfl⟩, w, hw, hsub⟩, hx, hF'⟩ := h
  rcases (T.isFacet_iff Fa').1 ⟨w, hw⟩ with ⟨z, hz, rfl⟩ | hch
  · exfalso
    apply hne
    have hwz : w = z := by
      have hw' := AffineRootSystem.mem_facet_self D.base.affineRoots w
      rw [hw] at hw'
      exact hw'
    subst hwz
    obtain ⟨n, hn⟩ := (T.isVertex_iff w).1 hz
    rw [T.facetClosure_eq_singleton hn] at hsub
    have huw : u = w := hsub (AffineRootSystem.mem_facet_self D.base.affineRoots u)
    subst huw
    apply Subtype.ext
    rw [hx, hF', hw]
  · exact ⟨g, Fa', hch, hF'⟩

/-- **Point counts of a dynamic parabolic at a vertex, relative rank one.** Let `y` be a vertex
in the facet `x`, `c` the number of chambers whose closure contains `y`, and `χ` a cocharacter of
the reductive quotient `Ḡ_x` whose contracting subgroup has a nontrivial group of rational
points. If the affine roots have a rank-one chart, then some chamber `C` has
`c - 1 ≤ #U(χ)(𝓀)` and `#Ḡ_C(𝓀) ≤ #Z(χ)(𝓀)`. -/
theorem exists_chamber_card_unipotent_card_levi (hD : D.SatisfiesGroupAxioms)
    (T : AffineRootSystem.RankOneChart D.base.affineRoots)
    (x : BuildingFacet D.base.toValuationBuildingData) (y : D.base.ReducedBuilding)
    (hyv : D.base.IsVertex y) (hyx : y ∈ x.val)
    (χ : (Gm (Spec (CommRingCat.of 𝓀[F]))).toGrp ⟶ (D.quotients.quotient x).quotient)
    (hU : Nat.card (RationalPoint.unipotent χ) ≠ 1) :
    ∃ C : BuildingFacet D.base.toValuationBuildingData, D.base.IsChamber C.val ∧
      (D.base.chambersThrough y).ncard - 1 ≤ Nat.card (RationalPoint.unipotent χ) ∧
      Nat.card (D.reductiveQuotientPoints C) ≤ Nat.card (RationalPoint.levi χ) := by
  have hA := hD.affineRootSystem.apartmentAxioms
  obtain ⟨-, -, hred⟩ := hD.reductiveQuotients.facets.reductive_quotients x
  have hGa : IsAffineHom (D.quotients.quotient x).quotient.X.hom := hred.isAffineHom
  have hfin : Finite (rationalPoints (D.quotients.quotient x).quotient) :=
    finite_reductiveQuotientPoints hD x
  obtain ⟨F', hpos, hfix⟩ := exists_incident_dynamic hD x χ
  have hUx : (facetPositiveSubgroup D x).relIndex (facetPositiveSubgroup D F'.val) =
      Nat.card (RationalPoint.unipotent χ) := by
    rw [hpos]; exact relIndex_facetPositiveSubgroup_reductionPreimage hD x _
  have hU0 : Nat.card (RationalPoint.unipotent χ) ≠ 0 := Nat.card_pos.ne'
  have hZ0 : Nat.card (RationalPoint.levi χ) ≠ 0 := Nat.card_pos.ne'
  have hne : x ≠ F'.val := by
    intro h
    apply hU
    rw [← hUx, ← h, Subgroup.relIndex_self]
  have hF'C := isChamber_of_facetPrecedes T x F'.val F'.property hne
  have hyx' : D.base.buildingFacetAt y = x := (D.base.buildingFacetAt_eq_iff_mem hA y x).2 hyx
  have hyF' : y ∈ D.base.buildingFacetClosure F'.val := by
    rw [D.base.mem_buildingFacetClosure_iff_facetPrecedes hA, hyx']
    exact F'.property
  refine ⟨F'.val, hF'C, ?_, ?_⟩
  · rw [← hUx]
    exact ncard_chambersThrough_sub_one_le hD T x F'.val y hyv hyx hF'C hyF' (hUx ▸ hU0)
  · -- the reduction preimage `A` of `P(χ)(𝓀)`
    set A := ((RationalPoint.parabolic χ).comap (D.quotients.quotient x).parahoricReduction).map
      (D.models.facetModels.model x).neutral.integralPoints.subtype with hAdef
    have hPA : facetPositiveSubgroup D F'.val ≤ A := by
      rw [hpos]
      exact Subgroup.map_mono (Subgroup.comap_mono (RationalPoint.unipotent_le_parabolic χ))
    have hxle : facetPositiveSubgroup D x ≤ facetPositiveSubgroup D F'.val :=
      facetPositiveSubgroup_le_of_precedes D x hD F'.val F'.property
    have hxA : (facetPositiveSubgroup D x).relIndex A =
        Nat.card (RationalPoint.unipotent χ) * Nat.card (RationalPoint.levi χ) := by
      rw [hAdef, relIndex_facetPositiveSubgroup_reductionPreimage hD x,
        @Dynamic.card_parabolic_eq _ _ _ hGa χ]
    have hFA : (facetPositiveSubgroup D F'.val).relIndex A = Nat.card (RationalPoint.levi χ) := by
      rw [← Subgroup.relIndex_mul_relIndex _ _ _ hxle hPA, hUx] at hxA
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hU0) hxA
    rw [card_reductiveQuotientPoints_eq_relIndex hD, ← hFA]
    exact Subgroup.relIndex_le_of_le_right hfix (hFA ▸ hZ0)

/-- **A dimension bound at a vertex, relative rank one.** Let `y` be a vertex in the facet `x`
with `q ^ m + 1` chambers through it, where `q = #𝓀`, and suppose every chamber `C` has
`#Ḡ_C(𝓀) > q - 1`. If a closed one-dimensional split torus `S̄` of `Ḡ_x` has opposite roots
`α`, `-α` on the Lie algebra of `Ḡ_x`, and the affine roots have a rank-one chart, then
`2 m + 2 ≤ dim Ḡ_x`. -/
theorem add_le_lieDimension_reductiveQuotient (hD : D.SatisfiesGroupAxioms)
    (T : AffineRootSystem.RankOneChart D.base.affineRoots)
    (x : BuildingFacet D.base.toValuationBuildingData) (y : D.base.ReducedBuilding)
    (hyv : D.base.IsVertex y) (hyx : y ∈ x.val)
    {S : CommGroupScheme (Spec (CommRingCat.of 𝓀[F]))} [IsAffineHom S.toGrp.X.hom]
    (hS : IsSplitTorus S.toGrp) (hS1 : Lie.dimension S.toGrp = 1)
    (j : S.toGrp ⟶ (D.quotients.quotient x).quotient) (hj : IsClosedSubgroup j)
    {α : characterLattice S} (hα : α ∈ roots j) (hα' : -α ∈ roots j) (m : ℕ)
    (hc : (D.base.chambersThrough y).ncard = Nat.card 𝓀[F] ^ m + 1)
    (hC : ∀ C : BuildingFacet D.base.toValuationBuildingData, D.base.IsChamber C.val →
      Nat.card 𝓀[F] - 1 < Nat.card (D.reductiveQuotientPoints C)) :
    2 * m + 2 ≤ Lie.dimension (D.quotients.quotient x).quotient := by
  obtain ⟨-, -, hred⟩ := hD.reductiveQuotients.facets.reductive_quotients x
  have hGa : IsAffineHom (D.quotients.quotient x).quotient.X.hom := hred.isAffineHom
  have hGs : Smooth (D.quotients.quotient x).quotient.X.hom := hred.smooth
  have hGc : ConnectedSpace (D.quotients.quotient x).quotient.X.left := hred.connectedSpace
  have hSs : Smooth S.toGrp.X.hom := hS.smooth
  have hq : 1 < Nat.card 𝓀[F] := Finite.one_lt_card
  have hSq : Nat.card (rationalPoints S.toGrp) = Nat.card 𝓀[F] - 1 := by
    rw [hS.card_rationalPoints, hS1, pow_one]
  -- the bounds attached to a cocharacter `ξ` with a nonzero contracting tangent space
  have key : ∀ ξ : cocharacterLattice S, 0 < Module.finrank 𝓀[F]
      (RelativeRoot.tangentSubmodule (Dynamic.unipotent (CommGroupScheme.groupHom ξ ≫ j))) →
      m ≤ Module.finrank 𝓀[F]
          (RelativeRoot.tangentSubmodule (Dynamic.unipotent (CommGroupScheme.groupHom ξ ≫ j))) ∧
        Lie.dimension S.toGrp < Module.finrank 𝓀[F]
          (RelativeRoot.tangentSubmodule (Dynamic.centralizer (CommGroupScheme.groupHom ξ ≫ j))) := by
    intro ξ hξ
    have hcardU := @Dynamic.card_unipotent_eq_pow_finrank _ _ _ hGa hGs _
      (CommGroupScheme.groupHom ξ ≫ j)
    have hU : Nat.card (RationalPoint.unipotent (CommGroupScheme.groupHom ξ ≫ j)) ≠ 1 := by
      rw [hcardU]
      exact (Nat.one_lt_pow hξ.ne' hq).ne'
    obtain ⟨C, hCc, h1, h2⟩ := exists_chamber_card_unipotent_card_levi hD T x y hyv hyx _ hU
    refine ⟨?_, ?_⟩
    · rw [hc, Nat.add_sub_cancel, hcardU] at h1
      exact (Nat.pow_le_pow_iff_right hq).1 h1
    · refine @Dynamic.lieDimension_lt_finrank_centralizer _ _ _ hGa hGs hGc _ _ hSs j hj ξ ?_
      rw [hSq]
      exact (lt_of_lt_of_le (hC C hCc) h2).ne
  obtain ⟨ν, hν⟩ := hS.exists_latticePairing_pos hα.1
  have hν' : 0 < latticePairing S (-α) (-ν) := by
    rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg]
    exact hν
  obtain ⟨hp, h0⟩ := key ν (@Dynamic.finrank_unipotent_pos_of_mem_roots _ _ _ hGa hGs _ hS j _ hα ν hν)
  obtain ⟨hm, -⟩ := key (-ν)
    (@Dynamic.finrank_unipotent_pos_of_mem_roots _ _ _ hGa hGs _ hS j _ hα' (-ν) hν')
  have hsum := @RelativeRoot.finrank_signed_dynamic_tangentSubmodules _ _ _ hGa
    inferInstance _ hS j ν
  calc 2 * m + 2 = (m + (Lie.dimension S.toGrp + 1)) + m := by rw [hS1]; ring
    _ ≤ _ + _ + _ := Nat.add_le_add (Nat.add_le_add hp h0) hm
    _ = _ := hsum

end Langlands.Geometry.Building.KPBuildingDatum
