import Langlands.Geometry.Building.RankOneVertexParabolic
import Langlands.Geometry.Building.RankOneIwahoriIndex
import Langlands.Geometry.Building.RankOneBuildingSymmetry
import Langlands.Geometry.Building.DepthZero.Definitions
import Langlands.BruhatTits.MaximalProP.AvailableChamberSplit
import Langlands.BruhatTits.MaximalProP.AvailableChamberMaximality
import Langlands.BruhatTits.MaximalProP.AvailableChamberUnipotent
import Langlands.BruhatTits.MaximalProP.AvailableFacetInputs
import Langlands.BruhatTits.MaximalProP.FacetPositiveTopology
import Langlands.BruhatTits.MaximalProP.FacetRadicalPreimage
import Langlands.BruhatTits.IntegralModels.PositiveProP
import Langlands.Geometry.Building.ZeroSubgroupCommutatorNormality
import Langlands.Geometry.Building.ZeroFixerNormalizerReduction

/-! # The order of the finite reductive quotient at a vertex, relative rank one

Let `D` be KP building data satisfying the group axioms whose affine roots have a rank-one chart.
For a vertex `y` of the reduced building, lying in the facet `x`, and a chamber `C` whose closure
contains `y`, the main theorem `KPBuildingDatum.card_reductiveQuotientPoints_vertex` computes

`#Ḡ_x(𝓀) = #Ḡ_C(𝓀) · (c - 1) · c`,

where `c` is the number of chambers whose closure contains `y`
(`ValuationBuildingData.chambersThrough`). It assumes that for every other such chamber `C'`,
`G(F)_{C,0+} ∩ G(F)_{C',0+} ⊆ G(F)_{x,0+}`. This is the order formula
`|B̄(𝓀)| · (|Ū(𝓀)| + 1)` of a finite group with a BN-pair of rank one. Here `|Ū(𝓀)| = c - 1`
and `B̄(𝓀)` has order `#Ḡ_C(𝓀) · (c - 1)`. The proof computes indices of subgroups of `G(F)`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Pointwise
open Langlands.GroupScheme Langlands.BruhatTits.IntegralModels Langlands.BruhatTits.MaximalProP
  Langlands.AlgebraicGeometry.PointTopology Langlands.Cohomology
open Langlands.Group Langlands.Group.TitsSystem Langlands.Group.RelativeWeyl

namespace Langlands.Geometry.Building.ValuationBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- The chambers of the reduced building `B(G)` whose closure contains the point `y`. -/
def chambersThrough (B : ValuationBuildingData G) (y : B.ReducedBuilding) :
    Set (BuildingFacet B) :=
  {C | B.IsChamber C.val ∧ y ∈ B.buildingFacetClosure C}

theorem mem_chambersThrough (B : ValuationBuildingData G) (y : B.ReducedBuilding)
    (C : BuildingFacet B) :
    C ∈ B.chambersThrough y ↔ B.IsChamber C.val ∧ y ∈ B.buildingFacetClosure C :=
  Iff.rfl

end Langlands.Geometry.Building.ValuationBuildingData

/-! ### A second chamber at an apartment vertex -/

namespace Langlands.Geometry.Building.ParahoricBuildingData.IsBuildingTitsSystem

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G} {Ca : Set P.Apartment} {W : Type u} [Group W]
  {π : P.normalizerInZero →* W} {Sgen : Set W}

variable (hD : P.toValuationBuildingData.SatisfiesApartmentAxioms)
  (hT : P.IsBuildingTitsSystem Ca π Sgen)
include hD hT

/-- **A second chamber at a vertex of an apartment chamber, rank one.** Let `Ca` be the
chamber `(n, n + 1)` of a rank-one chart and `x` one of its two vertices. Then the Iwahori
subgroup `I` of `Ca` lies in the stabilizer `G(F)^0_x` of the facet of `x`, the number of
chambers whose closure contains `x` is `[G(F)^0_x : I]`, and there is a chamber `Ca'` of the
apartment with a different image in the building, whose closure contains `x`, such that, if
`[I : I ∩ I']` is finite for the Iwahori subgroup `I'` of `Ca'`, the number of chambers whose
closure contains `x` is `[I : I ∩ I'] + 1`. -/
theorem exists_second_chamber_apartment_vertex
    (T : AffineRootSystem.RankOneChart P.affineRoots) {n : ℤ}
    (hCa : Ca = T.coord ⁻¹' Set.Ioo (n : ℝ) (n + 1)) {x : P.Apartment}
    (hx : T.coord x = n ∨ T.coord x = n + 1) :
    P.chamberZeroStabilizerIn Ca ≤
        P.facetZeroStabilizer (P.buildingFacetAt (P.apartmentMap x)) ∧
      {C : BuildingFacet P.toValuationBuildingData |
          P.IsChamber C.val ∧ P.apartmentMap x ∈ P.buildingFacetClosure C}.ncard =
        (P.chamberZeroStabilizerIn Ca).relIndex
          (P.facetZeroStabilizer (P.buildingFacetAt (P.apartmentMap x))) ∧
      ∃ (Ca' : Set P.Apartment) (hCa' : AffineRootSystem.IsChamber P.affineRoots Ca'),
        P.apartmentMap '' Ca' ≠ P.apartmentMap '' Ca ∧
        P.apartmentMap x ∈ P.buildingFacetClosure (chamberFacet hCa'.isFacet) ∧
        ((P.zeroStabilizer (P.apartmentMap '' Ca')).relIndex
            (P.zeroStabilizer (P.apartmentMap '' Ca)) ≠ 0 →
          {C : BuildingFacet P.toValuationBuildingData |
              P.IsChamber C.val ∧ P.apartmentMap x ∈ P.buildingFacetClosure C}.ncard =
            (P.zeroStabilizer (P.apartmentMap '' Ca')).relIndex
              (P.zeroStabilizer (P.apartmentMap '' Ca)) + 1) := by
  classical
  have hCaC : AffineRootSystem.IsChamber P.affineRoots Ca := (T.isChamber_iff Ca).2 ⟨n, hCa⟩
  have hI : P.chamberZeroStabilizerIn Ca ≤
      P.facetZeroStabilizer (P.buildingFacetAt (P.apartmentMap x)) := by
    obtain ⟨s, hs, hst⟩ := hT.exists_facetZeroStabilizer_eq_singleton hD T hCa hx
    rw [hst]
    exact hT.isTitsSystem.le_of_coe_eq rfl
  refine ⟨hI, hT.ncard_chambers_mem_closure_eq_relIndex hD _ hI, ?_⟩
  obtain ⟨m, hmx, hmI, hcount⟩ := hT.ncard_chambers_apartment_vertex hD T hCa hx
  set mp := normalizerInZeroPoint m with hmp
  have hCa'C : AffineRootSystem.IsChamber P.affineRoots (mp • Ca) :=
    hCaC.image (hD.range_le_extendedAffineWeylGroup ⟨mp, rfl⟩).1
  have hconj : conjugateSubgroup (m : P.zeroSubgroup) (P.chamberZeroStabilizerIn Ca) =
      P.zeroStabilizerIn (P.apartmentMap '' (mp • Ca)) := by
    rw [chamberZeroStabilizerIn, ← P.zeroStabilizerIn_smul, ← coe_normalizerInZeroPoint,
      P.normalizer_smul_image_apartmentMap]
  have hrel : (conjugateSubgroup (m : P.zeroSubgroup) (P.chamberZeroStabilizerIn Ca)).relIndex
      (P.chamberZeroStabilizerIn Ca) =
      (P.zeroStabilizer (P.apartmentMap '' (mp • Ca))).relIndex
        (P.zeroStabilizer (P.apartmentMap '' Ca)) := by
    rw [hconj, ← Subgroup.relIndex_map_map_of_injective _ _ P.zeroSubgroup.subtype_injective,
      map_zeroStabilizerIn, chamberZeroStabilizerIn, map_zeroStabilizerIn]
  let CmF : BuildingFacet P.toValuationBuildingData := chamberFacet hCa'C.isFacet
  have hstab : P.facetZeroStabilizer CmF =
      conjugateSubgroup (m : P.zeroSubgroup) (P.chamberZeroStabilizerIn Ca) := hconj.symm
  have hle : P.facetZeroStabilizer CmF ≤
      P.facetZeroStabilizer (P.buildingFacetAt (P.apartmentMap x)) := by
    rw [hstab]
    intro g hg
    rw [mem_conjugateSubgroup_iff_inv] at hg
    have := (P.facetZeroStabilizer _).mul_mem
      ((P.facetZeroStabilizer _).mul_mem hmx (hI hg)) ((P.facetZeroStabilizer _).inv_mem hmx)
    simpa [mul_assoc] using this
  have hprec := (hT.facetPrecedes_iff _ CmF).2 hle
  have hxcl : P.apartmentMap x ∈ P.buildingFacetClosure CmF :=
    (P.toValuationBuildingData.mem_buildingFacetClosure_iff_facetPrecedes hD CmF _).2 hprec
  refine ⟨mp • Ca, hCa'C, fun h => ?_, hxcl, fun hfin => ?_⟩
  · apply hmI
    apply (hT.isTitsSystem.conjugate_borel_eq_self_iff _).1
    rw [hconj]
    change P.zeroStabilizerIn (P.apartmentMap '' (mp • Ca)) =
      P.zeroStabilizerIn (P.apartmentMap '' Ca)
    rw [h]
  · have hfinite : Finite (P.chamberZeroStabilizerIn Ca ⧸
        (conjugateSubgroup (m : P.zeroSubgroup) (P.chamberZeroStabilizerIn Ca)).subgroupOf
          (P.chamberZeroStabilizerIn Ca)) := by
      have hne : ((conjugateSubgroup (m : P.zeroSubgroup)
          (P.chamberZeroStabilizerIn Ca)).subgroupOf (P.chamberZeroStabilizerIn Ca)).index ≠ 0 := by
        rw [← Subgroup.relIndex, hrel]
        exact hfin
      have : ((conjugateSubgroup (m : P.zeroSubgroup) (P.chamberZeroStabilizerIn Ca)).subgroupOf
          (P.chamberZeroStabilizerIn Ca)).FiniteIndex := ⟨hne⟩
      infer_instance
    rw [hcount hfinite, hrel]

end Langlands.Geometry.Building.ParahoricBuildingData.IsBuildingTitsSystem

namespace Langlands.Geometry.Building.KPBuildingDatum

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {D : KPBuildingDatum G}

local instance vertexQuotientAffine : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
local instance vertexQuotientPointTopology : TopologicalSpace (rationalPoints G) :=
  rationalPointTopology F G.X
local instance vertexQuotientTopologicalGroup [LocallyOfFiniteType G.X.hom] :
    IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
local instance vertexQuotientT2 : T2Space (rationalPoints G) := rationalPoint_t2Space F G

/-! ### Translating facets conjugates their fixers -/

/-- The fixer in `G(F)^0` of `g · F` is the `g`-conjugate of the fixer of `F`. -/
theorem facetZeroFixer_translateFacet (g : rationalPoints G)
    (Fc : BuildingFacet D.base.toValuationBuildingData) :
    facetZeroFixer D (D.base.toValuationBuildingData.facetTranslateEquiv g Fc) =
      conjugateSubgroup g (facetZeroFixer D Fc) := by
  ext p
  change p ∈ D.base.apartment.pointwiseFixer ((g • ·) '' Fc.val) ⊓ D.base.zeroSubgroup ↔
    p ∈ (D.base.apartment.pointwiseFixer Fc.val ⊓ D.base.zeroSubgroup).map
      (MulAut.conj g).toMonoidHom
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, Subgroup.mem_inf, Subgroup.mem_inf,
    KPApartmentData.mem_pointwiseFixer, KPApartmentData.mem_pointwiseFixer,
    Set.forall_mem_image]
  refine and_congr ?_ ⟨fun hp => ?_, fun hp => ?_⟩
  · refine forall₂_congr fun z _ => ?_
    rw [mul_smul, mul_smul, inv_smul_eq_iff]
  · simpa using D.base.normal_zeroSubgroup.conj_mem p hp g⁻¹
  · have h1 := D.base.normal_zeroSubgroup.conj_mem _ hp g
    rwa [show g * (g⁻¹ * p * g) * g⁻¹ = p by group] at h1

/-- The positive subgroup of `g · C`, for a chamber `C`, is the `g`-conjugate of that of `C`. -/
theorem facetPositiveSubgroup_translateFacet (hD : D.SatisfiesGroupAxioms) (g : rationalPoints G)
    (C : BuildingFacet D.base.toValuationBuildingData) (hC : D.base.IsChamber C.val) :
    facetPositiveSubgroup D (D.base.toValuationBuildingData.facetTranslateEquiv g C) =
      conjugateSubgroup g (facetPositiveSubgroup D C) :=
  chamber_positive_eq_conjugate_of_zeroFixer_eq hD (facetReductiveComparisons hD)
    (fun Fa => isProP_facetPositiveSubgroup hD localFieldPositiveProP Fa) C
    (D.base.toValuationBuildingData.facetTranslateEquiv g C) hC
    ((ValuationBuildingData.isChamber_translateFacet_iff g C).2 hC) g
    (facetZeroFixer_translateFacet g C)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffineHom G.X.hom] in
/-- Conjugation preserves relative indices. -/
theorem relIndex_conjugateSubgroup (g : rationalPoints G) (H K : Subgroup (rationalPoints G)) :
    (conjugateSubgroup g H).relIndex (conjugateSubgroup g K) = H.relIndex K :=
  Subgroup.relIndex_map_map_of_injective H K (MulAut.conj g).injective

/-! ### Indices of fixers and positive subgroups -/

/-- Under the group axioms, `#Ḡ_x(𝓀) = [P_x : P_{x,0+}]`, for `P_x` the fixer of the facet `x` in
`G(F)^0` and `P_{x,0+}` its positive subgroup. -/
theorem card_reductiveQuotientPoints_eq_relIndex (hD : D.SatisfiesGroupAxioms)
    (x : BuildingFacet D.base.toValuationBuildingData) :
    Nat.card (D.reductiveQuotientPoints x) =
      (facetPositiveSubgroup D x).relIndex (facetZeroFixer D x) := by
  let : HenselianLocalRing 𝒪[F] := henselianLocalRing_integer
  obtain ⟨hrad, hquot, -⟩ := hD.reductiveQuotients.facets.reductive_quotients x
  have hker : (D.parahoricReduction x).ker = D.parahoricRadical x :=
    (D.quotients.quotient x).ker_parahoricReduction hquot
  have h1 : Nat.card (D.reductiveQuotientPoints x) =
      Nat.card (D.parahoric x ⧸ D.parahoricRadical x) := by
    rw [← hker]
    exact (Nat.card_congr
      ((D.quotients.quotient x).depthZeroQuotientEquiv hrad hquot).toEquiv).symm
  have h2 : D.parahoric x = facetZeroFixer D x :=
    hD.bruhatTitsGroupSchemes.neutral_points (BuildingModelIndex.ofFacet x)
  rw [h1]
  change (facetPositiveSubgroup D x).relIndex (D.parahoric x) = _
  rw [h2]

/-- Under the group axioms the finite reductive quotient of a facet is finite. -/
theorem finite_reductiveQuotientPoints (hD : D.SatisfiesGroupAxioms)
    (x : BuildingFacet D.base.toValuationBuildingData) :
    Finite (D.reductiveQuotientPoints x) :=
  (D.quotients.quotient x).finite_quotientPoints_of_isConnectedReductive
    (hD.reductiveQuotients.facets.reductive_quotients x).2.2

/-- For a chamber `C'` and any facet `C`, the elements of `P_{C,0+}` fixing `C'` lie in
`P_{C',0+}`: they form a compact subgroup of the pro-`p` group `P_{C,0+}`, and `P_{C',0+}`
contains every pro-`p` subgroup of the fixer of `C'`. -/
theorem inf_facetZeroFixer_le_facetPositiveSubgroup (hD : D.SatisfiesGroupAxioms)
    (C C' : BuildingFacet D.base.toValuationBuildingData) (hC' : D.base.IsChamber C'.val) :
    facetPositiveSubgroup D C ⊓ facetZeroFixer D C' ≤ facetPositiveSubgroup D C' := by
  let : Smooth G.X.hom := D.base.isConnectedReductive.smooth
  apply le_chamber_positive_of_isProP hD (facetReductiveComparisons hD) C' hC' _ _ inf_le_right
  apply (isProP_facetPositiveSubgroup hD localFieldPositiveProP C).of_compact_le inf_le_left
  exact (isCompact_facetPositiveSubgroup D C).inter (isCompact_facetZeroFixer hD C')

/-- **A chamber fixer modulo a second chamber fixer.** For chambers `Ca`, `Ca'` of the apartment
with fixers `I`, `I'` in `G(F)^0` and with `I⁺` the positive subgroup of `Ca`,
`[I : I ∩ I'] = [I⁺ : I⁺ ∩ I']`: every element of `I` is `u z` with `u ∈ I⁺` and `z ∈ Z(F)^0`
(Iwahori decomposition, KP Axiom 4.1.16), and `Z(F)^0` lies in `I'`. -/
theorem relIndex_chamberFixer_eq_relIndex_positive (hD : D.SatisfiesGroupAxioms)
    {Ca Ca' : Set D.base.Apartment} (hCa : AffineRootSystem.IsChamber D.base.affineRoots Ca)
    (hCa' : AffineRootSystem.IsChamber D.base.affineRoots Ca') :
    (facetZeroFixer D (ParahoricBuildingData.chamberFacet hCa'.isFacet)).relIndex
        (facetZeroFixer D (ParahoricBuildingData.chamberFacet hCa.isFacet)) =
      (facetZeroFixer D (ParahoricBuildingData.chamberFacet hCa'.isFacet)).relIndex
        (facetPositiveSubgroup D (ParahoricBuildingData.chamberFacet hCa.isFacet)) := by
  obtain ⟨ν, hν, -⟩ := D.base.exists_genericCocharacter_eval_nonneg 0
  apply relIndex_eq_relIndex_of_forall_exists (facetPositiveSubgroup_le_facetZeroFixer D _ hD)
  intro b hb
  obtain ⟨q, hq⟩ := exists_chamber_positive_mul_centralizerZero hD hCa ν hν
    (isProP_chamber_unipotent_factor hD hCa ν) (isProP_chamber_unipotent_factor hD hCa (-ν)) b hb
  refine ⟨q.1, q.1.2, ?_⟩
  rw [hq, ← mul_assoc, inv_mul_cancel, one_mul, ← zeroStabilizer_eq_chamberFacetZeroFixer hD hCa']
  exact (hD.iwahoriDecomposition Ca' hCa' ν hν).map_centralizerZero_le ⟨q.2, q.2.2, rfl⟩

/-! ### The order at a vertex -/

/-- **The order of the finite reductive quotient at a vertex, relative rank one.** Let `y` be a
vertex of the building of `D`, `x` the facet containing it, `C` a chamber whose closure contains
`y`, and `c` the number of chambers whose closure contains `y`. Suppose that `D` satisfies the
group axioms, that its affine roots have a rank-one chart `T`, and that, for every chamber
`C' ≠ C` whose closure contains `y`, `G(F)_{C,0+} ∩ G(F)_{C',0+} ⊆ G(F)_{x,0+}`. Then
`#Ḡ_x(𝓀) = #Ḡ_C(𝓀) · (c - 1) · c`. -/
theorem card_reductiveQuotientPoints_vertex (hD : D.SatisfiesGroupAxioms)
    (T : AffineRootSystem.RankOneChart D.base.affineRoots)
    (x C : BuildingFacet D.base.toValuationBuildingData) (y : D.base.ReducedBuilding)
    (hyv : D.base.IsVertex y) (hyx : y ∈ x.val) (hC : D.base.IsChamber C.val)
    (hyC : y ∈ D.base.buildingFacetClosure C)
    (hcrux : ∀ C' : BuildingFacet D.base.toValuationBuildingData, D.base.IsChamber C'.val →
      C ≠ C' → y ∈ D.base.buildingFacetClosure C' →
        facetPositiveSubgroup D C ⊓ facetPositiveSubgroup D C' ≤ facetPositiveSubgroup D x) :
    Nat.card (D.reductiveQuotientPoints x) =
      Nat.card (D.reductiveQuotientPoints C) *
        ((D.base.chambersThrough y).ncard - 1) * (D.base.chambersThrough y).ncard := by
  classical
  unfold ValuationBuildingData.chambersThrough
  have hA := hD.affineRootSystem.apartmentAxioms
  obtain ⟨c, hcdef⟩ : ∃ c, c = {C' : BuildingFacet D.base.toValuationBuildingData |
      D.base.IsChamber C'.val ∧ y ∈ D.base.buildingFacetClosure C'}.ncard := ⟨_, rfl⟩
  rw [← hcdef]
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
  obtain ⟨hI, hcount, Ca', hCa'C, hne, hvcl', hidx⟩ :=
    hT.exists_second_chamber_apartment_vertex hA T hCa hvk
  -- the base facets `x₀ ∋ v`, `C₀ = Ca`, `C₁ = Ca'`
  set x₀ := D.base.buildingFacetAt (D.base.apartmentMap v) with hx₀
  set C₀ := ParahoricBuildingData.chamberFacet hCaC.isFacet with hC₀
  set C₁ := ParahoricBuildingData.chamberFacet hCa'C.isFacet with hC₁
  have hfix₀ : D.base.zeroStabilizer (D.base.apartmentMap '' Ca) = facetZeroFixer D C₀ :=
    zeroStabilizer_eq_chamberFacetZeroFixer hD hCaC
  have hfix₁ : D.base.zeroStabilizer (D.base.apartmentMap '' Ca') = facetZeroFixer D C₁ :=
    zeroStabilizer_eq_chamberFacetZeroFixer hD hCa'C
  have hfixx : (D.base.facetZeroStabilizer x₀).map D.base.zeroSubgroup.subtype =
      facetZeroFixer D x₀ := map_facetZeroStabilizer_eq_facetZeroFixer hD x₀
  have hmap₀ : (D.base.chamberZeroStabilizerIn Ca).map D.base.zeroSubgroup.subtype =
      facetZeroFixer D C₀ := by
    rw [ParahoricBuildingData.chamberZeroStabilizerIn, D.base.map_zeroStabilizerIn, hfix₀]
  have hle₀ : facetZeroFixer D C₀ ≤ facetZeroFixer D x₀ := by
    rw [← hmap₀, ← hfixx]
    exact Subgroup.map_mono hI
  have hcount₀ : {C' : BuildingFacet D.base.toValuationBuildingData |
      D.base.IsChamber C'.val ∧ D.base.apartmentMap v ∈ D.base.buildingFacetClosure C'}.ncard =
      (facetZeroFixer D C₀).relIndex (facetZeroFixer D x₀) := by
    rw [hcount, ← hmap₀, ← hfixx,
      Subgroup.relIndex_map_map_of_injective _ _ D.base.zeroSubgroup.subtype_injective]
  -- the facet `x` is `g • x₀`
  have hyx' : D.base.buildingFacetAt y = x := (D.base.buildingFacetAt_eq_iff_mem hA y x).2 hyx
  have hxx₀ : x = D.base.toValuationBuildingData.facetTranslateEquiv g x₀ := by
    rw [← hyx']
    apply (D.base.buildingFacetAt_eq_iff_mem hA y _).2
    exact ⟨D.base.apartmentMap v, D.base.mem_buildingFacetAt _, hvy⟩
  -- the second chamber `C' = g • C₁`
  set C' := D.base.toValuationBuildingData.facetTranslateEquiv g C₁ with hC'
  have hC'ch : D.base.IsChamber C'.val :=
    (ValuationBuildingData.isChamber_translateFacet_iff g C₁).2 (isChamber_chamberFacet hCa'C)
  have hCC' : C ≠ C' := by
    intro h
    apply hne
    have h' := congrArg (D.base.toValuationBuildingData.facetTranslateEquiv g⁻¹) (hCC₀.symm.trans h)
    rw [D.base.toValuationBuildingData.facetTranslateEquiv_inv_apply,
      D.base.toValuationBuildingData.facetTranslateEquiv_inv_apply] at h'
    exact (congrArg Subtype.val h').symm
  have hyC' : y ∈ D.base.buildingFacetClosure C' := by
    rw [← hvy]
    exact (ValuationBuildingData.smul_mem_buildingFacetClosure_translateFacet_iff g C₁ _).2 hvcl'
  -- conjugation by `g`
  have hPC : facetZeroFixer D C = conjugateSubgroup g (facetZeroFixer D C₀) := by
    rw [hCC₀]; exact facetZeroFixer_translateFacet g C₀
  have hPx : facetZeroFixer D x = conjugateSubgroup g (facetZeroFixer D x₀) := by
    rw [hxx₀]; exact facetZeroFixer_translateFacet g x₀
  have hPC' : facetZeroFixer D C' = conjugateSubgroup g (facetZeroFixer D C₁) :=
    facetZeroFixer_translateFacet g C₁
  have hPCp : facetPositiveSubgroup D C = conjugateSubgroup g (facetPositiveSubgroup D C₀) := by
    rw [hCC₀]; exact facetPositiveSubgroup_translateFacet hD g C₀ hC₀ch
  -- the chamber count is `[P_x : P_C]`
  have hc : c = (facetZeroFixer D C).relIndex (facetZeroFixer D x) := by
    rw [hcdef, ← hvy, ValuationBuildingData.ncard_chambers_smul, hcount₀, hPC, hPx,
      relIndex_conjugateSubgroup]
  have hCx : facetZeroFixer D C ≤ facetZeroFixer D x := by
    rw [hPC, hPx]; exact Subgroup.map_mono hle₀
  -- `d = [P_{C₀} : P_{C₀} ∩ P_{C₁}]`, read at `C` and `C'`
  set d := (facetZeroFixer D C₁).relIndex (facetZeroFixer D C₀) with hd
  have hd' : (facetZeroFixer D C').relIndex (facetPositiveSubgroup D C) = d := by
    rw [hd, relIndex_chamberFixer_eq_relIndex_positive hD hCaC hCa'C, hPC', hPCp,
      relIndex_conjugateSubgroup]
  -- `P_{x,0+} = P_{C,0+} ∩ P_{C'}`
  have hxC : FacetPrecedes D.base.toValuationBuildingData x C := by
    rw [← hyx']; exact (D.base.mem_buildingFacetClosure_iff_facetPrecedes hA C y).1 hyC
  have hxC' : FacetPrecedes D.base.toValuationBuildingData x C' := by
    rw [← hyx']; exact (D.base.mem_buildingFacetClosure_iff_facetPrecedes hA C' y).1 hyC'
  have hPxp : facetPositiveSubgroup D x = facetPositiveSubgroup D C ⊓ facetZeroFixer D C' := by
    apply le_antisymm
    · exact le_inf (facetPositiveSubgroup_le_of_precedes D x hD C hxC)
        ((facetPositiveSubgroup_le_of_precedes D x hD C' hxC').trans
          (facetPositiveSubgroup_le_facetZeroFixer D C' hD))
    · intro p hp
      exact hcrux C' hC'ch hCC' hyC'
        ⟨hp.1, inf_facetZeroFixer_le_facetPositiveSubgroup hD C C' hC'ch hp⟩
  have hd'' : (facetPositiveSubgroup D x).relIndex (facetPositiveSubgroup D C) = d := by
    rw [hPxp, Subgroup.inf_relIndex_left, hd']
  -- `#Ḡ_x = d · #Ḡ_C · c`
  have hxle : facetPositiveSubgroup D x ≤ facetPositiveSubgroup D C :=
    facetPositiveSubgroup_le_of_precedes D x hD C hxC
  have hCple : facetPositiveSubgroup D C ≤ facetZeroFixer D C :=
    facetPositiveSubgroup_le_facetZeroFixer D C hD
  have hmul : Nat.card (D.reductiveQuotientPoints x) =
      d * Nat.card (D.reductiveQuotientPoints C) * c := by
    rw [card_reductiveQuotientPoints_eq_relIndex hD, card_reductiveQuotientPoints_eq_relIndex hD,
      hc, ← hd'', Subgroup.relIndex_mul_relIndex _ _ _ hxle hCple,
      Subgroup.relIndex_mul_relIndex _ _ _ (hxle.trans hCple) hCx]
  have hpos : Nat.card (D.reductiveQuotientPoints x) ≠ 0 := by
    have := finite_reductiveQuotientPoints hD x
    exact Nat.card_pos.ne'
  have hd0 : d ≠ 0 := by
    intro h0
    rw [hmul, h0, zero_mul, zero_mul] at hpos
    exact hpos rfl
  have hcd : c = d + 1 := by
    rw [hcdef, ← hvy, ValuationBuildingData.ncard_chambers_smul]
    have := hidx (by rw [hfix₀, hfix₁]; exact hd0)
    rw [this, hfix₀, hfix₁]
  rw [hmul, hcd, Nat.add_sub_cancel]
  ring

end Langlands.Geometry.Building.KPBuildingDatum
