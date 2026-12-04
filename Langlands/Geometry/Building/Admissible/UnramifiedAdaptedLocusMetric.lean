import Langlands.Geometry.Building.Admissible.UnramifiedTorusTranslation
import Langlands.Geometry.Building.Admissible.ClosestPoint.Coordinates
import Langlands.GroupScheme.Rational.CharacterRestrictionProof
import Langlands.GroupScheme.Rational.MaximalSplitTorusSubgroup
import Langlands.GroupScheme.Rational.RelativeSplitCentralDirectionsProof

/-! # Closedness and segment containment of the adapted locus

For integer-valued building data, every enlarged apartment displacement is the image of a real
cocharacter direction (`enlargedTranslation_surjective`). For a fixed source chart, the adapted
chart conditions are equalities between isometric maps on a split-torus locus
(`closed_geodesic_adaptedChart_of_translate`). Over the maximal unramified extension, the
split-torus loci and the adapted loci are closed and contain the geodesics between their points
(`closed_geodesic_enlargedTorusLocus`, `closed_geodesic_adaptedPair`). -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Set unitInterval
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.BruhatTits Langlands.LocalGalois.Separable Langlands.Geometry.Metric.KP

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.Geometry.Building

private theorem containsGeodesics_iInter {X : Type*} [MetricSpace X]
    {Index : Sort*} {D : Index → Set X} (hD : ∀ i, ContainsGeodesics (D i)) :
    ContainsGeodesics (⋂ i, D i) := by
  intro y hy z hz c hc p hp
  exact mem_iInter.mpr fun i => hD i (mem_iInter.mp hy i) (mem_iInter.mp hz i) c hc hp

private theorem eq_at_segment_point {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (hnpc : IsNonpositivelyCurved Y) {L R : X → Y} (hL : Isometry L) (hR : Isometry R)
    {y z p : X} (hy : L y = R y) (hz : L z = R z)
    (hp : dist y p + dist p z = dist y z) : L p = R p := by
  apply eq_of_dist_eq_of_dist_add_eq hnpc (x := L y) (y := L z)
  · rw [hL.dist_eq, hy, hR.dist_eq]
  · rw [hL.dist_eq, hz, hR.dist_eq]
  · rwa [hL.dist_eq, hL.dist_eq, hL.dist_eq]

private theorem closed_geodesic_equalizers {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (hnpc : IsNonpositivelyCurved Y) {D : Set X} (hD : IsClosed D ∧ ContainsGeodesics D)
    {Index : Type*} {L R : Index → D → Y} (hL : ∀ i, Isometry (L i))
    (hR : ∀ i, Isometry (R i)) :
    IsClosed {y : X | ∃ hy : y ∈ D, ∀ i, L i ⟨y, hy⟩ = R i ⟨y, hy⟩} ∧
      ContainsGeodesics {y : X | ∃ hy : y ∈ D, ∀ i, L i ⟨y, hy⟩ = R i ⟨y, hy⟩} := by
  constructor
  · have heq : {y : X | ∃ hy : y ∈ D, ∀ i, L i ⟨y, hy⟩ = R i ⟨y, hy⟩} =
        Subtype.val '' (⋂ i, {p : D | L i p = R i p}) := by
      ext y
      constructor
      · rintro ⟨hy, h⟩
        exact ⟨⟨y, hy⟩, mem_iInter.mpr h, rfl⟩
      · rintro ⟨⟨p, hp⟩, h, rfl⟩
        exact ⟨hp, mem_iInter.mp h⟩
    rw [heq]
    exact hD.1.isClosedMap_subtype_val _ (isClosed_iInter fun i =>
      isClosed_eq (hL i).continuous (hR i).continuous)
  · rintro y ⟨hy, hyEq⟩ z ⟨hz, hzEq⟩ c hc _ ⟨t, rfl⟩
    refine ⟨hD.2 hy hz c hc (mem_range_self t), fun i => ?_⟩
    apply eq_at_segment_point hnpc (hL i) (hR i) (hyEq i) (hzEq i)
    change dist y (c t) + dist (c t) z = dist y z
    rw [hc.dist_source, hc.dist_target]
    ring

namespace IntegerValuationBuildingData

variable {k : Type u} [Field k] {v : Valuation k (WithZero (Multiplicative ℤ))}
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- For a fixed source chart `g · x₀`, suppose that cocharacter translations `τ w` on the
split-torus locus of `f(g S g⁻¹)` are isometries computed in every chart containing that torus.
Then the target points satisfying the enlarged adapted-chart conditions form a closed set
containing the geodesics between its points. -/
theorem closed_geodesic_adaptedChart_of_translate (B : IntegerValuationBuildingData v G)
    (C : IntegerValuationBuildingData v H) [MetricSpace C.EnlargedBuilding]
    (hnpc : IsNonpositivelyCurved C.EnlargedBuilding)
    (hsmul : ∀ h : rationalPoints H, Isometry (fun y : C.EnlargedBuilding => h • y))
    (f : G ⟶ H) (hV : Function.Surjective B.enlargedTranslation)
    (g : rationalPoints G) (x₀ : B.EnlargedApartment)
    (hD : IsClosed (C.enlargedTorusLocus (B.i ≫ (G.innerIso g).hom ≫ f)) ∧
      ContainsGeodesics (C.enlargedTorusLocus (B.i ≫ (G.innerIso g).hom ≫ f)))
    (τ : V B.S → C.enlargedTorusLocus (B.i ≫ (G.innerIso g).hom ≫ f) → C.EnlargedBuilding)
    (hiso : ∀ w, Isometry (τ w))
    (hτ : ∀ (h : rationalPoints H) (φ : B.S ⟶ C.S) (a : C.EnlargedApartment),
      B.i ≫ (G.innerIso g).hom ≫ f = CommGroupScheme.groupHom φ ≫ C.i ≫ (H.innerIso h).hom →
      ∀ (w : V B.S) (y : C.enlargedTorusLocus (B.i ≫ (G.innerIso g).hom ≫ f)),
        C.enlargedTranslatedApartmentMap h a = y.val → τ w y = C.enlargedChartTranslate h φ a w) :
    IsClosed {y : C.EnlargedBuilding | ∃ (h : rationalPoints H) (φ : B.S ⟶ C.S)
        (y₀ : C.EnlargedApartment),
        C.enlargedTranslatedApartmentMap h y₀ = y ∧ IsAdaptedChart B C f g x₀ h φ y₀} ∧
      ContainsGeodesics {y : C.EnlargedBuilding | ∃ (h : rationalPoints H) (φ : B.S ⟶ C.S)
        (y₀ : C.EnlargedApartment),
        C.enlargedTranslatedApartmentMap h y₀ = y ∧ IsAdaptedChart B C f g x₀ h φ y₀} := by
  let D := C.enlargedTorusLocus (B.i ≫ (G.innerIso g).hom ≫ f)
  let N := Σ n : normalizerPoints B.i, Σ w : V B.S, {w' : V B.S //
    n • (B.enlargedTranslation w +ᵥ x₀) = B.enlargedTranslation w' +ᵥ x₀}
  let P := Σ w : V B.S,
    B.enlargedStabilizer (B.enlargedTranslatedApartmentMap g (B.enlargedTranslation w +ᵥ x₀))
  let L : N ⊕ P → D → C.EnlargedBuilding
    | .inl n, y => rationalPoints.map f (g * (n.1 : rationalPoints G) * g⁻¹) • τ n.2.1 y
    | .inr p, y => rationalPoints.map f (p.2 : rationalPoints G) • τ p.1 y
  let R : N ⊕ P → D → C.EnlargedBuilding
    | .inl n, y => τ n.2.2.val y
    | .inr p, y => τ p.1 y
  have hL : ∀ i, Isometry (L i) := by
    rintro (n | p)
    · exact (hsmul (rationalPoints.map f (g * (n.1 : rationalPoints G) * g⁻¹))).comp (hiso n.2.1)
    · exact (hsmul (rationalPoints.map f (p.2 : rationalPoints G))).comp (hiso p.1)
  have hR : ∀ i, Isometry (R i) := by
    rintro (n | p)
    · exact hiso n.2.2.val
    · exact hiso p.1
  have heq : {y : C.EnlargedBuilding | ∃ (h : rationalPoints H) (φ : B.S ⟶ C.S)
        (y₀ : C.EnlargedApartment),
        C.enlargedTranslatedApartmentMap h y₀ = y ∧ IsAdaptedChart B C f g x₀ h φ y₀} =
      {y : C.EnlargedBuilding | ∃ hy : y ∈ D, ∀ i, L i ⟨y, hy⟩ = R i ⟨y, hy⟩} := by
    ext y
    constructor
    · rintro ⟨h, φ, a, ha, hA⟩
      have hy : y ∈ D := ⟨h, φ, hA.isChartTorusMap, a, ha⟩
      have hτ' (w : V B.S) : τ w ⟨y, hy⟩ = C.enlargedChartTranslate h φ a w :=
        hτ h φ a hA.isChartTorusMap w ⟨y, hy⟩ ha
      refine ⟨hy, ?_⟩
      rintro (⟨n, w, w', hw⟩ | ⟨w, q, hq⟩)
      · change rationalPoints.map f (g * (n : rationalPoints G) * g⁻¹) • τ w ⟨y, hy⟩ =
          τ w' ⟨y, hy⟩
        rw [hτ', hτ']
        exact hA.normalizer_equivariant n w w' hw
      · change rationalPoints.map f q • τ w ⟨y, hy⟩ = τ w ⟨y, hy⟩
        rw [hτ']
        exact hA.stabilizer_le w hq
    · rintro ⟨hy, h⟩
      obtain ⟨h', φ, hφ, a, ha⟩ := show y ∈ D from hy
      have hτ' (w : V B.S) : τ w ⟨y, hy⟩ = C.enlargedChartTranslate h' φ a w :=
        hτ h' φ a hφ w ⟨y, hy⟩ ha
      have hequiv (n : normalizerPoints B.i) (w w' : V B.S)
          (hw : n • (B.enlargedTranslation w +ᵥ x₀) = B.enlargedTranslation w' +ᵥ x₀) :
          rationalPoints.map f (g * (n : rationalPoints G) * g⁻¹) •
            C.enlargedChartTranslate h' φ a w = C.enlargedChartTranslate h' φ a w' := by
        have he := h (.inl ⟨n, w, w', hw⟩)
        change rationalPoints.map f (g * (n : rationalPoints G) * g⁻¹) • τ w ⟨y, hy⟩ =
          τ w' ⟨y, hy⟩ at he
        rwa [hτ', hτ'] at he
      refine ⟨h', φ, a, ha, ⟨hφ, ?_, hequiv, ?_⟩⟩
      · intro n
        obtain ⟨w, hw⟩ := hV (n • x₀ -ᵥ x₀)
        have hn : n • (B.enlargedTranslation 0 +ᵥ x₀) = B.enlargedTranslation w +ᵥ x₀ := by
          rw [map_zero, zero_vadd, hw, vsub_vadd]
        have h0 : C.enlargedChartTranslate h' φ a 0 = C.enlargedTranslatedApartmentMap h' a := by
          simp only [enlargedChartTranslate, map_zero, zero_vadd]
        have he := hequiv n 0 w hn
        rw [h0] at he
        exact ⟨w, he⟩
      · intro w q hq
        have he := h (.inr ⟨w, q, hq⟩)
        change rationalPoints.map f q • τ w ⟨y, hy⟩ = τ w ⟨y, hy⟩ at he
        rw [hτ'] at he
        exact he
  rw [heq]
  exact closed_geodesic_equalizers hnpc hD hL hR

end IntegerValuationBuildingData

open IntegerValuationBuildingData

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {B : MaximalUnramified.BuildingData F G} (C : MaximalUnramified.BuildingData F H)
  [MetricSpace C.EnlargedBuilding]
  (hC : C.IsEnlargedRootMetric) (hnpc : IsNonpositivelyCurved C.EnlargedBuilding)

include hC hnpc

/-- The split-torus locus is closed and contains geodesics between its points. -/
theorem closed_geodesic_enlargedTorusLocus
    {T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
    {j : T.toGrp ⟶ H} (hj : IsSplitSubtorus j) :
    IsClosed (C.enlargedTorusLocus j) ∧ ContainsGeodesics (C.enlargedTorusLocus j) := by
  let U := characterValuationKernel (MaximalUnramified.valuation F) T.toGrp
  let Z (t : U) : Set C.EnlargedBuilding := {y | rationalPoints.map j t.val • y = y}
  have heq : C.enlargedTorusLocus j = ⋂ t, Z t := by
    ext y
    rw [C.mem_enlargedTorusLocus_iff_fixed hj, mem_iInter]
    exact ⟨fun h t => h t.val t.property, fun h t ht => h ⟨t, ht⟩⟩
  rw [heq]
  have hiso (t : U) := C.isometry_smul_of_isEnlargedRootMetric hC (rationalPoints.map j t.val)
  constructor
  · exact isClosed_iInter fun t => isClosed_eq (hiso t).continuous continuous_id
  · apply containsGeodesics_iInter
    rintro t y hy z hz c hc p ⟨s, rfl⟩
    show rationalPoints.map j t.val • c s = c s
    apply eq_at_segment_point hnpc (hiso t) isometry_id hy hz
    rw [hc.dist_source, hc.dist_target]
    ring

/-- For a fixed source point the enlarged adapted locus is closed and contains geodesics. -/
theorem closed_geodesic_adaptedPair
    {f : G ⟶ H} (hf : IsClosedSubgroup f)
    {A : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} {aG : A.toGrp ⟶ G}
    (haG : IsSplitComponent aG) (x : B.EnlargedBuilding) :
    IsClosed {y : C.EnlargedBuilding | IsAdaptedPair B C f aG x y} ∧
      ContainsGeodesics {y : C.EnlargedBuilding | IsAdaptedPair B C f aG x y} := by
  let Z (g : rationalPoints G) (a : B.EnlargedApartment) : Set C.EnlargedBuilding :=
    {y | ∃ (h : rationalPoints H) (φ : B.S ⟶ C.S) (b : C.EnlargedApartment),
      C.enlargedTranslatedApartmentMap h b = y ∧ IsAdaptedChart B C f g a h φ b}
  have heq : {y | IsAdaptedPair B C f aG x y} =
      C.enlargedTorusLocus (aG ≫ f) ∩ ⋂ g, ⋂ a, ⋂ (_ : B.enlargedTranslatedApartmentMap g a = x),
        Z g a := by
    ext y
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Z]
    exact ⟨fun h => ⟨h.mem_enlargedTorusLocus, h.isAdaptedChart⟩, fun ⟨ha, h⟩ => ⟨ha, h⟩⟩
  rw [heq]
  have hA := C.closed_geodesic_enlargedTorusLocus hC hnpc
    (haG.isCentralSplitTorus.isSplitSubtorus.comp hf)
  have hj (g : rationalPoints G) : IsSplitSubtorus (B.i ≫ (G.innerIso g).hom ≫ f) := by
    rw [show B.i ≫ (G.innerIso g).hom ≫ f = (B.i ≫ (G.innerIso g).hom) ≫ f from
      (Category.assoc _ _ _).symm]
    exact ((B.isMaximalSplitTorus.comp_iso (G.innerIso g)).isSplitSubtorus).comp hf
  have hZ (g : rationalPoints G) (a : B.EnlargedApartment) :
      IsClosed (Z g a) ∧ ContainsGeodesics (Z g a) :=
    closed_geodesic_adaptedChart_of_translate B C hnpc
      (C.isometry_smul_of_isEnlargedRootMetric hC) f (B.enlargedTranslation_surjective haG) g a
      (C.closed_geodesic_enlargedTorusLocus hC hnpc (hj g))
      (fun w y => C.enlargedTorusTranslate w y)
      (C.isometry_enlargedTorusTranslate hC hnpc (hj g))
      (fun _ _ _ hφ w y ha => C.enlargedTorusTranslate_chart hC hnpc hφ w y ha)
  exact ⟨hA.1.inter (isClosed_iInter fun g => isClosed_iInter fun a => isClosed_iInter fun _ =>
      (hZ g a).1),
    hA.2.inter (containsGeodesics_iInter fun g => containsGeodesics_iInter fun a =>
      containsGeodesics_iInter fun _ => (hZ g a).2)⟩

end MaximalUnramified.BuildingData
end Langlands.Geometry.Building
