import Langlands.Geometry.Building.ApartmentQuotientSegment
import Langlands.Geometry.Building.IntegerValuationAffineWeylProof
import Langlands.Geometry.Building.IntegerValuationCommonApartmentsProof
import Langlands.Geometry.Building.IntegerValuationVertexFixedLocus
import Langlands.Geometry.Building.ValuationBuildingChartIso

/-! # Rigidity of chart comparisons of integer-valued buildings -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

namespace KPApartmentData.IsChartIso

variable {k K : Type u} [Field k] [Field K]
  {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {i : S.toGrp ⟶ G} [Mono i.hom.hom.left] {ω : kˣ → ℝ}
  {T : CommGroupScheme (Spec (CommRingCat.of K))}
  {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
  {j : T.toGrp ⟶ H} [Mono j.hom.hom.left] {ω' : Kˣ → ℝ}
  {D : KPApartmentData i ω} {E : KPApartmentData j ω'}
  {θ : rationalPoints G →* rationalPoints H} {c : rationalPoints H}
  {a : D.Apartment ≃ᵃ[ℝ] E.Apartment} {Φ : D.ReducedBuilding ≃ E.ReducedBuilding}

theorem smul_apply (h : D.IsChartIso E θ c a Φ) (g : rationalPoints G)
    (y : D.ReducedBuilding) : Φ (g • y) = θ g • Φ y := by
  obtain ⟨p, x, rfl⟩ := D.exists_smul_apartmentMap y
  rw [smul_smul, h.map_smul_apartmentMap, h.map_smul_apartmentMap,
    map_mul, mul_assoc, mul_smul]

theorem apply_apartmentMap_lineMap (h : D.IsChartIso E θ c a Φ)
    (hH : IsConnectedReductive H) (hj : IsMaximalSplitTorus j) (hcommon : E.HasCommonApartments)
    (x y : D.Apartment) (t : Set.Icc (0 : ℝ) 1) :
    Φ (D.apartmentMap (AffineMap.lineMap x y (t : ℝ))) =
      E.chosenSegmentPoint hcommon (Φ (D.apartmentMap x)) (Φ (D.apartmentMap y)) t := by
  have hbase (z : D.Apartment) : Φ (D.apartmentMap z) = c • E.apartmentMap (a z) := by
    simpa only [one_smul, map_one, one_mul] using h.map_smul_apartmentMap 1 z
  rw [hbase, hbase x, hbase y, a.apply_lineMap,
    E.chosenSegmentPoint_smul_apartmentMap hH hj hcommon]

end KPApartmentData.IsChartIso

namespace IntegerValuationBuildingData

variable {k K : Type u} [Field k] [Field K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} {w : Valuation K (WithZero (Multiplicative ℤ))}
  {B : IntegerValuationBuildingData v G} {C : IntegerValuationBuildingData w H}

set_option maxHeartbeats 600000 in
/-- Two chart comparisons along the same surjective point homomorphism agree.
Vertex stabilizers give agreement on vertices, and segment interpolation extends it
over each closed facet. -/
theorem chartIso_eq
    (hv : ∃ t : kˣ, IntegerValuation.order v t = 1)
    (hw : ∃ t : Kˣ, IntegerValuation.order w t = 1)
    {θ : rationalPoints G →* rationalPoints H} (hθ : Function.Surjective θ)
    {c₁ c₂ : rationalPoints H} {a₁ a₂ : B.Apartment ≃ᵃ[ℝ] C.Apartment}
    {Φ₁ Φ₂ : B.ReducedBuilding ≃ C.ReducedBuilding}
    (h₁ : B.apartment.IsChartIso C.apartment θ c₁ a₁ Φ₁)
    (h₂ : B.apartment.IsChartIso C.apartment θ c₂ a₂ Φ₂) :
    Φ₁ = Φ₂ := by
  classical
  have hcommon := C.hasCommonApartments hw
  have hvertex (x : B.Apartment) (hx : AffineRootSystem.IsVertex B.affineRoots x) :
      Φ₁ (B.apartmentMap x) = Φ₂ (B.apartmentMap x) := by
    have h₁x : C.IsVertex (Φ₁ (B.apartmentMap x)) := by
      refine ⟨c₁, a₁ x, ?_, ?_⟩
      · simpa only [one_smul, map_one, one_mul] using (h₁.map_smul_apartmentMap 1 x).symm
      · change AffineRootSystem.IsVertex C.apartment.affineRoots (a₁ x)
        rw [← h₁.transportedRoots_eq]
        exact (AffineRootSystem.isVertex_transportedRoots_iff a₁ B.affineRoots x).mpr hx
    symm
    apply C.eq_of_vertex_of_fixed_by_oneStabilizer_of_commonApartments hcommon h₁x
    intro p hp
    obtain ⟨g, rfl⟩ := hθ p
    have hg : g • B.apartmentMap x = B.apartmentMap x := by
      apply Φ₁.injective
      rw [h₁.smul_apply]
      exact (C.mem_oneStabilizer.mp hp).2
    rw [← h₂.smul_apply, hg]
  apply Equiv.ext
  intro y
  obtain ⟨g, x, rfl⟩ := B.apartment.exists_smul_apartmentMap y
  rw [h₁.smul_apply, h₂.smul_apply]
  congr 1
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : Fintype (relativeRoots B.i) := (B.isMaximalSplitTorus.1.1.finite_relativeRoots B.i).fintype
  let := RootTranslationMetric.normedAddCommGroup B.i
  let := RootTranslationMetric.normedSpace B.i
  let := RootTranslationMetric.finiteDimensional B.i
  let e : TranslationSpace B.i ≃ᵃ[ℝ] B.Apartment := AffineEquiv.vaddConst ℝ x
  let Z : Set (TranslationSpace B.i) := {v | Φ₁ (B.apartmentMap (e v)) = Φ₂ (B.apartmentMap (e v))}
  have hZ : Convex ℝ Z := by
    refine convex_iff_segment_subset.mpr fun p hp q hq => ?_
    rw [segment_eq_image_lineMap]
    rintro _ ⟨t, ht, rfl⟩
    change Φ₁ (B.apartmentMap (e (AffineMap.lineMap p q t))) =
      Φ₂ (B.apartmentMap (e (AffineMap.lineMap p q t)))
    rw [e.apply_lineMap,
      h₁.apply_apartmentMap_lineMap C.isConnectedReductive C.isMaximalSplitTorus hcommon
        (e p) (e q) ⟨t, ht⟩,
      h₂.apply_apartmentMap_lineMap C.isConnectedReductive C.isMaximalSplitTorus hcommon
        (e p) (e q) ⟨t, ht⟩]
    exact congrArg₂ (fun a b => C.apartment.chosenSegmentPoint hcommon a b ⟨t, ht⟩) hp hq
  have hΨ := (B.isAffineRootSystemWithRankZero_affineRoots hv).transport e.symm
  have hsub :
      convexHull ℝ (↑(AffineRootSystem.facetClosureVertexFinset hΨ (e.symm x)) :
        Set (TranslationSpace B.i)) ⊆ Z := by
    apply convexHull_min _ hZ
    intro p hp
    rw [Finset.mem_coe, AffineRootSystem.mem_facetClosureVertexFinset] at hp
    apply hvertex (e p)
    rw [← AffineRootSystem.isVertex_transportedRoots_iff e.symm B.affineRoots,
      e.symm_apply_apply]
    exact hp.2
  have hmem : e.symm x ∈ Z := hsub (by
    rw [AffineRootSystem.convexHull_facetClosureVertexFinset]
    exact AffineRootSystem.mem_facetClosure_self _ _)
  simpa only [Z, Set.mem_ofPred_eq, e.apply_symm_apply] using hmem

end IntegerValuationBuildingData

end Langlands.Geometry.Building
