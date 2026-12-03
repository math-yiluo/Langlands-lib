import Langlands.Geometry.Building.TameDescent.FiniteUnramifiedUpperBuildingComparison
import Langlands.Geometry.Building.BuildingFacetVertices
import Langlands.Geometry.Building.FieldIsoCoefficientChart
import Langlands.Geometry.Building.ValuationBuildingQuotientComparison

/-! # Restriction of the coefficient action in a finite unramified tower -/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

namespace ValuationBuildingData

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
  (B : ValuationBuildingData H)

/-- An injective apartment chart reflects singleton facets. -/
private theorem isVertex_of_isFacet_singleton (hinj : Function.Injective B.apartmentMap)
    {y : B.ReducedBuilding} (hy : B.IsFacet {y}) : B.IsVertex y := by
  obtain ⟨g, A, ⟨x, rfl⟩, h⟩ := hy
  have hx : B.translatedApartmentMap g x = y := by
    apply Set.mem_singleton_iff.mp
    rw [h]
    exact ⟨x, AffineRootSystem.mem_facet_self _ _, rfl⟩
  refine ⟨g, x, hx, ?_⟩
  apply (B.translatedApartmentMap_injective hinj g).image_injective
  rw [Set.image_singleton, hx]
  exact h.symm

/-- A point fixed by the stabilizer of a vertex is that vertex. -/
private theorem eq_of_vertex_of_fixed_by_fixer (hcommon : B.apartment.HasCommonApartments)
    {x : B.ReducedBuilding} (hx : B.IsVertex x) (y : B.ReducedBuilding)
    (hfix : ∀ p : rationalPoints H, p • x = x → p • y = y) : y = x := by
  obtain ⟨g, a, rfl, ha⟩ := hx
  have heq : g⁻¹ • y = B.apartmentMap a := by
    apply B.apartment.eq_of_vertex_of_fixed_by_sharpFixer_of_commonApartments
      B.isConnectedReductive B.isMaximalSplitTorus hcommon ha
    intro p hp
    have hpa := B.mem_fixer.mp (B.sharpFixer_le_fixer a hp)
    have hp' : (g * p * g⁻¹) • (g • B.apartmentMap a) = g • B.apartmentMap a := by
      rw [mul_smul, inv_smul_smul, mul_smul, hpa]
    change p • (g⁻¹ • y) = g⁻¹ • y
    calc
      p • (g⁻¹ • y) = g⁻¹ • ((g * p * g⁻¹) • y) := by
        simp only [smul_smul, ← mul_assoc, inv_mul_cancel, one_mul]
      _ = g⁻¹ • y := congrArg (fun z : B.ReducedBuilding => g⁻¹ • z) (hfix _ hp')
  rw [← heq, smul_inv_smul]

end ValuationBuildingData

namespace KPBuildingDatum.UpperBuildingComparison

variable {F l : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l] [Algebra F l]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {D : KPBuildingDatum G} {D' : KPBuildingDatum (baseChanged F l G)}
  {P : D.UnramifiedFixedBuildingData} {Q : D'.UnramifiedFixedBuildingData}
  [finiteAlgebra : Algebra l (inertiaFixedField F)] [IsScalarTower F l (inertiaFixedField F)]
  [upperAlgebra : Algebra (inertiaFixedField l) (inertiaFixedField F)]

variable [upperTower : @IsScalarTower l (inertiaFixedField l) (inertiaFixedField F)
  inferInstance upperAlgebra.toSMul finiteAlgebra.toSMul]

variable (C : UpperBuildingComparison P Q)

local notation "K" => inertiaFixedField F
local notation "L" => inertiaFixedField l
local notation "B" => D'.base.toValuationBuildingData
local notation "embUpper" => (fun y : D'.base.ReducedBuilding => C.equiv (Q.emb y))
local notation "res" => (AlgEquiv.restrictNormalHom l : (K ≃ₐ[F] K) →* (l ≃ₐ[F] l))

/-- On a translated finite-field chart, its image in the common upper building
preserves the affine parameter of interpolation. -/
theorem equiv_emb_translated_lineMap (g : rationalPoints (baseChanged F l G))
    (x y : (B).Apartment) (t : Set.Icc (0 : ℝ) 1) :
    embUpper ((B).translatedApartmentMap g (AffineMap.lineMap x y (t : ℝ))) =
      P.upper.apartment.chosenSegmentPoint
        (P.upper.hasCommonApartments (MaximalUnramified.exists_order_eq_one F))
        (embUpper ((B).translatedApartmentMap g x)) (embUpper ((B).translatedApartmentMap g y)) t := by
  obtain ⟨T, i, f, hT⟩ := (Q.apartments g).1
  obtain ⟨h, _, b, _, _, hb, _, _, _⟩ := (Q.apartments g).2 T i f hT
  obtain ⟨c, _, a, _, hE⟩ := C.chart
  have hmap (z : (B).Apartment) : embUpper ((B).translatedApartmentMap g z) =
      (upperGroupPointMap F l L K G h * c) • P.upper.apartmentMap (a (b z)) := by
    change C.equiv (Q.emb (D'.base.translatedApartmentMap g z)) = _
    rw [hb]
    exact hE.map_smul_apartmentMap h (b z)
  rw [hmap, hmap x, hmap y, b.apply_lineMap, a.apply_lineMap,
    P.upper.apartment.chosenSegmentPoint_smul_apartmentMap
      P.upper.isConnectedReductive P.upper.isMaximalSplitTorus]

variable [IsGalois F l]

/-- The subgroup fixing the finite field is normal in the upper Galois group,
so its fixed building is stable under every upper automorphism. -/
private theorem action_mem_range (e : L ≃ₐ[l] K) (he : ∀ x : L, algebraMap L K x = e x)
    (σ : K ≃ₐ[F] K) (y : (B).ReducedBuilding) :
    P.coeff.action σ (embUpper y) ∈ Set.range (C.equiv ∘ Q.emb) := by
  have hy : embUpper y ∈ Set.range (C.equiv ∘ Q.emb) := Set.mem_range_self y
  rw [C.range_equiv_emb e he] at hy ⊢
  intro τ
  have hτ : τ.restrictScalars F ∈ (res).ker := by
    rw [inertiaFixedField_restrictNormalHom_ker]
    exact ⟨τ, rfl⟩
  have hn : σ⁻¹ * τ.restrictScalars F * σ ∈ (res).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hτ,
      mul_one, inv_mul_cancel]
  rw [inertiaFixedField_restrictNormalHom_ker] at hn
  obtain ⟨ν, hν⟩ := hn
  change ν.restrictScalars F = σ⁻¹ * τ.restrictScalars F * σ at hν
  calc
    P.coeff.action (τ.restrictScalars F) (P.coeff.action σ (embUpper y)) =
        P.coeff.action σ (P.coeff.action (ν.restrictScalars F) (embUpper y)) := by
      simp only [← Equiv.Perm.mul_apply, ← map_mul, hν, mul_inv_cancel_left, mul_assoc]
    _ = P.coeff.action σ (embUpper y) := by rw [hy ν]

/-- The restricted upper action agrees with an affine building isomorphism
whose semilinear map on rational points is the restricted coefficient automorphism. -/
theorem equiv_emb_action_of_isEquivariantBuildingIso
    (e : L ≃ₐ[l] K) (he : ∀ x : L, algebraMap L K x = e x)
    (hD' : D'.SatisfiesGroupAxioms) (σ : K ≃ₐ[F] K) (s : l ≃ₐ[F] l) (hs : res σ = s)
    (Φ : Equiv.Perm (B).ReducedBuilding)
    (hΦ : (B).IsEquivariantBuildingIso B (rationalConjugate F l G s).toMonoidHom Φ)
    (y : (B).ReducedBuilding) : embUpper (Φ y) = P.coeff.action σ (embUpper y) := by
  classical
  have hinj : Function.Injective embUpper := C.equiv.injective.comp Q.injective
  have hcommon : (B).apartment.HasCommonApartments := hD'.building.hasCommonApartments _
  have hsemilinear (p : rationalPoints (baseChanged F l G)) (x : (B).ReducedBuilding) :
      P.coeff.action σ (C.equiv (Q.emb (p • x))) = relativeRationalExtend F l K G
        (rationalConjugate F l G s p) • P.coeff.action σ (C.equiv (Q.emb x)) := by
    rw [C.equiv_emb_smul, P.coeff.action_smul,
      relativeRationalExtend_conjugate_of_commutes F l K G s σ]
    intro b
    rw [← hs]
    exact σ.restrictNormal_commutes l b
  have hvertex (x : (B).ReducedBuilding) (hx : (B).IsVertex x) :
      embUpper (Φ x) = P.coeff.action σ (embUpper x) := by
    have hfacet := (hΦ.1.isFacet_image_iff {x}).mpr (hx.isFacet_singleton B)
    rw [Set.image_singleton] at hfacet
    have hx' := (B).isVertex_of_isFacet_singleton hD'.affineRootSystem.compatibleApartmentFacets.injective hfacet
    obtain ⟨z, hz⟩ := C.action_mem_range e he σ x
    change embUpper z = P.coeff.action σ (embUpper x) at hz
    rw [← hz]
    congr 1
    symm
    apply (B).eq_of_vertex_of_fixed_by_fixer hcommon hx'
    intro p hp
    obtain ⟨q, rfl⟩ := (rationalConjugate F l G s).surjective p
    have hq : q • x = x := Φ.injective ((hΦ.2 q x).trans hp)
    apply hinj
    change C.equiv (Q.emb (rationalConjugate F l G s q • z)) = C.equiv (Q.emb z)
    change C.equiv (Q.emb z) = P.coeff.action σ (C.equiv (Q.emb x)) at hz
    rw [C.equiv_emb_smul, hz, ← hsemilinear, hq]
  obtain ⟨g, x, rfl⟩ := (B).exists_smul_apartmentMap y
  change embUpper (Φ ((B).translatedApartmentMap g x)) =
    P.coeff.action σ (embUpper ((B).translatedApartmentMap g x))
  obtain ⟨g', a, ha⟩ := hΦ.1.exists_affineEquiv g
  obtain ⟨b, hb⟩ := P.chart σ
  have hU := P.upper.hasCommonApartments (MaximalUnramified.exists_order_eq_one F)
  have hpres (u v : P.upper.ReducedBuilding) (t : Set.Icc (0 : ℝ) 1) :
      P.coeff.action σ (P.upper.apartment.chosenSegmentPoint hU u v t) =
        P.upper.apartment.chosenSegmentPoint hU
          (P.coeff.action σ u) (P.coeff.action σ v) t := by
    obtain ⟨p, m, n, rfl, rfl⟩ := hU u v
    change P.coeff.action σ (P.upper.apartment.chosenSegmentPoint hU
      ((p : rationalPoints (baseChanged F K G)) • P.upper.apartmentMap m)
      ((p : rationalPoints (baseChanged F K G)) • P.upper.apartmentMap n) t) =
        P.upper.apartment.chosenSegmentPoint hU
          (P.coeff.action σ (p • P.upper.apartmentMap m))
          (P.coeff.action σ (p • P.upper.apartmentMap n)) t
    rw [P.upper.apartment.chosenSegmentPoint_smul_apartmentMap
      P.upper.isConnectedReductive P.upper.isMaximalSplitTorus hU,
      hb.map_smul_apartmentMap, hb.map_smul_apartmentMap, hb.map_smul_apartmentMap,
      b.apply_lineMap, P.upper.apartment.chosenSegmentPoint_smul_apartmentMap
        P.upper.isConnectedReductive P.upper.isMaximalSplitTorus hU]
  let : Fintype (relativeRoots (B).i) := (B).metricRootFintype
  let := RootTranslationMetric.normedAddCommGroup (B).i
  let := RootTranslationMetric.normedSpace (B).i
  let := RootTranslationMetric.finiteDimensional (B).i
  let d : TranslationSpace (B).i ≃ᵃ[ℝ] (B).Apartment := AffineEquiv.vaddConst ℝ x
  let Z : Set (TranslationSpace (B).i) := {w | embUpper (Φ ((B).translatedApartmentMap g (d w))) =
      P.coeff.action σ (embUpper ((B).translatedApartmentMap g (d w)))}
  have hZ : Convex ℝ Z := by
    refine convex_iff_segment_subset.mpr fun p hp q hq => ?_
    rw [segment_eq_image_lineMap]
    rintro _ ⟨t, ht, rfl⟩
    change embUpper (Φ ((B).translatedApartmentMap g (d (AffineMap.lineMap p q t)))) =
      P.coeff.action σ (embUpper ((B).translatedApartmentMap g (d (AffineMap.lineMap p q t))))
    rw [d.apply_lineMap, ha, a.apply_lineMap,
      C.equiv_emb_translated_lineMap g' _ _ ⟨t, ht⟩,
      C.equiv_emb_translated_lineMap g _ _ ⟨t, ht⟩, hpres, ← ha, ← ha]
    exact congrArg₂ (fun u v => P.upper.apartment.chosenSegmentPoint hU u v ⟨t, ht⟩) hp hq
  have hΨ := hD'.affineRootSystem.apartmentAxioms.isAffineRootSystem_affineRoots.transport d.symm
  have hsub : convexHull ℝ (↑(AffineRootSystem.facetClosureVertexFinset hΨ (d.symm x)) :
      Set (TranslationSpace (B).i)) ⊆ Z := by
    apply convexHull_min _ hZ
    intro p hp
    rw [Finset.mem_coe, AffineRootSystem.mem_facetClosureVertexFinset] at hp
    apply hvertex
    refine ⟨g, d p, rfl, ?_⟩
    rw [← AffineRootSystem.isVertex_transportedRoots_iff d.symm (B).affineRoots,
      d.symm_apply_apply]
    exact hp.2
  have hmem : d.symm x ∈ Z := hsub (by
    rw [AffineRootSystem.convexHull_facetClosureVertexFinset]
    exact AffineRootSystem.mem_facetClosure_self _ _)
  simpa only [Z, Set.mem_ofPred_eq, d.apply_symm_apply] using hmem

end KPBuildingDatum.UpperBuildingComparison

end Langlands.Geometry.Building
