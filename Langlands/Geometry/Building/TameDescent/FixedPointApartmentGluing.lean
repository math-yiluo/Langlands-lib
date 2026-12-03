import Langlands.Geometry.Building.TameDescent.FiniteGroupChartAction
import Langlands.Geometry.Building.TameDescent.FixedApartmentChartGluingStatement
import Langlands.Geometry.Building.ApartmentQuotientSegment
import Langlands.Geometry.Building.AffineFacetFiniteVertices
import Langlands.Geometry.Building.BuildingFacetIncidence
import Langlands.Geometry.Building.GenericVertexApartmentRigidity
import Langlands.Geometry.Building.IntegerBuildingFacetPartition
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.GroupScheme.Rational.ParabolicCocharacterConjugacy

/-!
# Gluing a fixed apartment chart into a fixed-point map

`fixedApartmentChartGluing` proves `FixedApartmentChartGluingStatement`. The chart descends
along the apartment quotient presentation of the reduced building of `G`
(`ApartmentQuotient.lift`). The sharp fixer of an apartment point fixes the chart images of the
vertices of its closed facet, and hence, by convexity of fixed sets in an apartment, the chart
image of the point itself.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

namespace MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {BG : BuildingData F G} {BH : BuildingData F H}

/-- If a group element fixes an affine chart's images of the vertices of a closed source facet,
it fixes the chart's image of the whole facet closure. -/
theorem smul_translatedApartmentMap_comp_eq_of_vertices_fixed
    (h : rationalPoints H) (a : BG.Apartment →ᵃ[ℝ] BH.Apartment) (p : BG.Apartment)
    {g : rationalPoints H}
    (hfix : ∀ q ∈ AffineRootSystem.facetClosure BG.affineRoots p,
      AffineRootSystem.IsVertex BG.affineRoots q →
        g • BH.translatedApartmentMap h (a q) = BH.translatedApartmentMap h (a q))
    {x : BG.Apartment} (hx : x ∈ AffineRootSystem.facetClosure BG.affineRoots p) :
    g • BH.translatedApartmentMap h (a x) = BH.translatedApartmentMap h (a x) := by
  classical
  let := BG.rootDistanceFintype
  let := RootTranslationMetric.normedAddCommGroup BG.i
  let := RootTranslationMetric.normedSpace BG.i
  have := RootTranslationMetric.finiteDimensional BG.i
  let e : TranslationSpace BG.i ≃ᵃ[ℝ] BG.Apartment := AffineEquiv.vaddConst ℝ p
  have hΨ :=
    (BG.isAffineRootSystemWithRankZero_affineRoots (exists_order_eq_one F)).transport e.symm
  let s : Set (TranslationSpace BG.i) :=
    {v | g • BH.translatedApartmentMap h (a (e v)) = BH.translatedApartmentMap h (a (e v))}
  have hs : Convex ℝ s := by
    rw [convex_iff_segment_subset]
    intro u hu v hv w hw
    rw [segment_eq_image_lineMap] at hw
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hw
    change g • BH.translatedApartmentMap h (a (e (AffineMap.lineMap u v t))) = _
    simp only [e.apply_lineMap, a.apply_lineMap]
    have heq (r : BH.Apartment) :
        g • BH.translatedApartmentMap h r = BH.translatedApartmentMap h r ↔
          (h⁻¹ * g * h) • BH.apartmentMap r = BH.apartmentMap r := by
      change g • (h • BH.apartmentMap r) = h • BH.apartmentMap r ↔ _
      rw [mul_smul, mul_smul]
      exact inv_smul_eq_iff.symm
    exact (heq _).mpr (BH.apartment.smul_apartmentMap_lineMap_of_two_eq
      BH.isConnectedReductive BH.isMaximalSplitTorus _ _ _ _ _
      ((heq _).mp hu) ((heq _).mp hv) ht0 ht1)
  have hsub : (↑(AffineRootSystem.facetClosureVertexFinset hΨ (e.symm p)) : Set _) ⊆ s := by
    intro v hv
    rw [Finset.mem_coe, AffineRootSystem.mem_facetClosureVertexFinset] at hv
    apply hfix
    · rw [← AffineRootSystem.mem_facetClosure_transportedRoots_iff e.symm BG.affineRoots,
        e.symm_apply_apply]
      exact hv.1
    · rw [← AffineRootSystem.isVertex_transportedRoots_iff e.symm BG.affineRoots,
        e.symm_apply_apply]
      exact hv.2
  have hx' : e.symm x ∈ convexHull ℝ
      (↑(AffineRootSystem.facetClosureVertexFinset hΨ (e.symm p)) : Set _) := by
    rw [AffineRootSystem.convexHull_facetClosureVertexFinset]
    exact (AffineRootSystem.mem_facetClosure_transportedRoots_iff e.symm BG.affineRoots p x).2 hx
  have he := convexHull_min hsub hs hx'
  change g • BH.translatedApartmentMap h (a (e (e.symm x))) = _ at he
  simpa only [e.apply_symm_apply] using he

/-- **Gluing a fixed apartment chart.** The chart descends from the apartment quotient
presentation of the reduced building of `G` to a fixed-point map. -/
theorem IsFixedApartmentChart.exists_fixedPointEmbedding
    {Θ : Type u} [Group Θ] {θ : Θ →* Aut H} {ρ : Θ →* Equiv.Perm BH.ReducedBuilding}
    (hρ : IsThetaBuildingAction F θ BH ρ)
    {C : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
    {c : C ⟶ H} (hc : IsFixedPointRepresentation θ c) {j : G ⟶ C}
    {h : rationalPoints H} {f : BG.S ⟶ BH.S} {a : BG.Apartment →ᵃ[ℝ] BH.Apartment}
    (hchart : IsFixedApartmentChart BG BH (j ≫ c) ρ h f a) :
    ∃ emb : BG.ReducedBuilding → BH.ReducedBuilding,
      IsFixedPointEmbedding BG BH (j ≫ c) ρ emb := by
  obtain ⟨htor, hlin, hinj, hnorm, hvert, hfixed, hcover⟩ := hchart
  let : MulAction (rationalPoints G) BH.ReducedBuilding :=
    MulAction.compHom _ (rationalPoints.map (j ≫ c))
  let b : BG.Apartment →[normalizerPoints BG.i] BH.ReducedBuilding :=
    ⟨fun x => BH.translatedApartmentMap h (a x), hnorm⟩
  have hb (x : BG.Apartment) : BG.apartment.sharpFixerFamily x ≤
      MulAction.stabilizer (rationalPoints G) (b x) := by
    intro g hg
    apply MulAction.mem_stabilizer_iff.mpr
    change rationalPoints.map (j ≫ c) g • BH.translatedApartmentMap h (a x) = _
    apply smul_translatedApartmentMap_comp_eq_of_vertices_fixed h a x _
      (AffineRootSystem.mem_facetClosure_self _ _)
    intro q hq hqv
    exact hvert q hqv g (BG.sharpFixer_le_oneStabilizer q
      (BG.apartment.sharpFixer_singleton_le_of_mem_facetClosure
        BG.affineRoot_mem_or_two_smul_mem hq hg))
  let emb := ApartmentQuotient.lift BG.apartment.sharpFixerFamily b hb
  have hemb (g : rationalPoints G) (x : BG.Apartment) :
      emb (BG.translatedApartmentMap g x) =
        rationalPoints.map (j ≫ c) g • BH.translatedApartmentMap h (a x) := by
    change emb (g • ApartmentQuotient.apartment BG.apartment.sharpFixerFamily x) = _
    rw [map_smul]
    change g • ApartmentQuotient.lift BG.apartment.sharpFixerFamily b hb
      (ApartmentQuotient.apartment BG.apartment.sharpFixerFamily x) = _
    rw [ApartmentQuotient.lift_apartment]
    rfl
  refine ⟨emb, ⟨?_, fun g x => emb.map_smul g x, ?_, ?_⟩⟩
  · apply ApartmentQuotient.lift_injective _ _ _ (commonApartments F G BG)
    exact (BH.translatedApartmentMap_injective (BH.apartment.apartmentMap_injective
      BH.isConnectedReductive BH.isMaximalSplitTorus) h).comp hinj
  · ext y
    constructor
    · rintro ⟨x, rfl⟩ t
      obtain ⟨g, q, rfl⟩ := BG.exists_smul_apartmentMap x
      change ρ t (emb (BG.translatedApartmentMap g q)) = emb (BG.translatedApartmentMap g q)
      rw [hemb, hρ.map_smul_of_fixedPointRepresentation hc j, hfixed]
    · intro hy
      obtain ⟨g, x, rfl⟩ := hcover y hy
      exact ⟨BG.translatedApartmentMap g x, hemb g x⟩
  · intro g
    refine ⟨rationalPoints.map (j ≫ c) g * h, f, a, ?_, ?_, hlin⟩
    · have htor' : (CommGroupScheme.groupHom f ≫ BH.i) ≫ (H.innerIso h).hom =
          (BG.i ≫ j) ≫ c := by
        simpa only [Category.assoc] using htor
      rw [H.innerIso_mul_hom]
      simp only [← Category.assoc]
      rw [htor']
      simp only [Category.assoc]
      rw [rationalPoints.map_apply, ← Category.assoc j c, comp_innerIso_hom_comp (j ≫ c) g]
    · intro x
      rw [hemb]
      exact (mul_smul _ _ _).symm

end MaximalUnramified

/-- Proof of `FixedApartmentChartGluingStatement`. -/
theorem fixedApartmentChartGluing : FixedApartmentChartGluingStatement.{u} := by
  intro F _ _ _ _ H _ Θ _ θ C c hc G _ j BH BG ρ hρ h f a hchart
  exact hchart.exists_fixedPointEmbedding hρ hc

end Langlands.Geometry.Building
