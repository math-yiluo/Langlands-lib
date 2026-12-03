import Langlands.Geometry.Building.Admissible.SplitAdaptedChart
import Langlands.Geometry.Building.Admissible.SplitAdaptedFixedPoint
import Langlands.Geometry.Building.Admissible.SplitAdaptedSpecialPoint
import Langlands.Geometry.Building.IntegerBuildingFacetOrder
import Langlands.GroupScheme.Rational.RootGeneratedWeylRepresentatives
import Langlands.GroupScheme.Rational.RelativeRootSystemProof

/-! # The normalizer at a split special point -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building.IntegerValuationBuildingData

variable {k : Type u} [Field k] {v : Valuation k (WithZero (Multiplicative ℤ))}
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (B : IntegerValuationBuildingData v G) (B' : IntegerValuationBuildingData v H)

omit [IsAffineHom H.X.hom] in
private theorem exists_sharpFixer_relativeReflection
    (hunit : ∃ t : kˣ, IntegerValuation.order v t = 1) (hmax : IsMaximalTorus B.i)
    {x : B.Apartment} (hx : AffineRootSystem.IsSpecialPoint B.affineRoots x)
    (a : relativeRoots B.i) :
    ∃ n : normalizerPoints B.i, (n : rationalPoints G) ∈ B.sharpFixer {x} ∧
      weylAction B.i n a.val = -a.val ∧
      n.val ∈ (RelativeRoot.kernelCentralizer B.i a.val).carrier (Over.mk (𝟙 _)) := by
  have : Smooth G.X.hom := B.isConnectedReductive.smooth
  obtain ⟨g, hg, hg1, hgval⟩ := B.exists_root_value_eq_zero_of_isSpecialPoint hunit hmax hx a
  obtain ⟨p, hp⟩ := B.hasOppositeFactorPairs a.val a.property g hg hg1
  have hflip := hp.weylAction_eq_neg B.i B.isMaximalSplitTorus.isSplitSubtorus.1
    a.property.1 hg hg1
  have hneg : -a.val ∈ relativeRoots B.i :=
    hflip ▸ weylAction_mapsTo_relativeRoots B.i (B.reflectionElement hp) a.property
  have h₁ := x.isValuation.opposite a a.property g hg hg1 p.1 hp.1 p.2 hp.2.1 hp.2.2
  have h₂ := x.isValuation.opposite_snd a.property hg hg1 hp.1 hp.2.1 hp.2.2
  rw [hgval, add_zero] at h₁ h₂
  have hmem {b : relativeRoots B.i} {r : rationalPoints G}
      (hr : r ∈ B.rootGroup b) (hrval : x.val b r = 0) : r ∈ B.sharpFixer {x} := by
    apply B.apartment.rootFixer_le_sharpFixer b {x}
    rw [B.apartment.rootFixer_singleton]
    exact KPApartmentData.mem_filtration.mpr ⟨hr, by rw [hrval, WithTop.coe_zero]⟩
  refine ⟨B.reflectionElement hp, ?_, hflip, hp.mem_kernelCentralizer B.i hg⟩
  rw [B.coe_reflectionElement]
  have hp₁ := hmem (b := ⟨-a.val, hneg⟩) hp.1 h₁
  have hp₂ := hmem (b := ⟨-a.val, hneg⟩) hp.2.1 h₂
  exact (B.sharpFixer {x}).mul_mem ((B.sharpFixer {x}).mul_mem hp₁ (hmem hg hgval)) hp₂

omit [IsAffineHom H.X.hom] in
/-- At a split special point the normalizer is the product of the torus points and normalizer
points in the sharp fixer. -/
theorem exists_mul_sharpFixer_eq_normalizer_of_isSpecialPoint
    (hunit : ∃ t : kˣ, IntegerValuation.order v t = 1) (hmax : IsMaximalTorus B.i)
    {x : B.Apartment} (hx : AffineRootSystem.IsSpecialPoint B.affineRoots x)
    (n : normalizerPoints B.i) :
    ∃ (s : rationalPoints B.S.toGrp) (r : rationalPoints G), r ∈ B.sharpFixer {x} ∧
      (n : rationalPoints G) = rationalPoints.map B.i s * r := by
  have : Smooth G.X.hom := B.isConnectedReductive.smooth
  have hT := B.isMaximalSplitTorus.isSplitSubtorus.1
  have hroot : HasRelativeRootSystem B.i :=
    relativeRootSystem k G B.isConnectedReductive B.S B.i B.isMaximalSplitTorus
  choose reps hreps hflip hker using B.exists_sharpFixer_relativeReflection hunit hmax hx
  let D := RelativeRootReflectionData.ofKernelCentralizingRepresentatives B.i hT reps hflip hker
  have hsurj := D.subgroupRelativeWeylMap_surjective_of_generation
    (D.closure_representatives_eq_top hT (hroot.finite_relativeRoots B.i hT) hroot)
    (B.sharpFixer {x}) hreps
  obtain ⟨r, hr, z, hz, heq⟩ :=
    (subgroupRelativeWeylMap_surjective_iff B.i (B.sharpFixer {x})).mp hsurj n⁻¹
  have hz' : z ∈ (SubgroupFunctor.range B.i).carrier (Over.mk (𝟙 _)) := by
    rw [← maximalTorusCentralizer k G B.isConnectedReductive B.S B.i hmax,
      torusCentralizer_carrier_base]
    exact hz
  obtain ⟨s, hs⟩ := SubgroupFunctor.mem_range.mp hz'
  change rationalPoints.map B.i s = z at hs
  refine ⟨s⁻¹, r⁻¹, (B.sharpFixer {x}).inv_mem hr, ?_⟩
  simpa only [Subgroup.coe_inv, inv_inv, mul_inv_rev, map_inv, hs] using congrArg Inv.inv heq

/-- In compatible charts, the displacement of the source special point by a normalizer point
also gives the target displacement. -/
theorem normalizer_displacement_of_nested_stabilizers
    (hunit : ∃ t : kˣ, IntegerValuation.order v t = 1) (hmax : IsMaximalTorus B.i)
    {f : G ⟶ H} {h : rationalPoints H} {φ : B.S ⟶ B'.S}
    (hφ : IsChartTorusMap B B' f 1 h φ)
    (x : B.EnlargedApartment) (y : B'.EnlargedApartment)
    (hx : AffineRootSystem.IsSpecialPoint B.affineRoots x.1)
    (hK : B.enlargedStabilizer (B.enlargedTranslatedApartmentMap 1 x) ≤
      (B'.enlargedStabilizer (B'.enlargedTranslatedApartmentMap h y)).comap (rationalPoints.map f))
    (n : normalizerPoints B.i) :
    ∃ u : V B.S, n • x = B.enlargedTranslation u +ᵥ x ∧
      rationalPoints.map f (n : rationalPoints G) • B'.enlargedTranslatedApartmentMap h y =
        B'.enlargedChartTranslate h φ y u := by
  obtain ⟨s, r, hr, hn⟩ := B.exists_mul_sharpFixer_eq_normalizer_of_isSpecialPoint hunit hmax hx n
  have hrX : r ∈ B.enlargedStabilizer (B.enlargedTranslatedApartmentMap 1 x) := by
    rw [B.enlargedStabilizer_eq_oneStabilizer]
    simpa only [enlargedTranslatedApartmentMap, one_smul] using B.sharpFixer_le_oneStabilizer x.1 hr
  have hrY := hK hrX
  let u := splitTorusTranslation (v := v) B.isMaximalSplitTorus.isSplitSubtorus.1 s
  refine ⟨u, ?_, ?_⟩
  · have heq : B.enlargedTranslatedApartmentMap 1 (n • x) =
        B.enlargedTranslatedApartmentMap 1 (B.enlargedTranslation u +ᵥ x) := by
      rw [← B.normalizer_smul_enlargedTranslatedApartmentMap, hn, mul_smul,
        MulAction.mem_stabilizer_iff.mp hrX]
      exact B.splitTorus_smul_enlargedApartmentMap s x
    simp only [enlargedTranslatedApartmentMap, one_smul, Prod.ext_iff] at heq
    exact Prod.ext (B.apartmentMap_injective heq.1) heq.2
  · have hφ' : B.i ≫ f = CommGroupScheme.groupHom φ ≫ B'.i ≫ (H.innerIso h).hom := by
      simpa only [IsChartTorusMap, innerIso_one_hom, Category.id_comp] using hφ
    have hrY' : rationalPoints.map f r ∈ B'.enlargedStabilizer
        (B'.enlargedTranslatedApartmentMap h y) := hrY
    rw [hn, map_mul, mul_smul, MulAction.mem_stabilizer_iff.mp hrY',
      ← rationalPoints.map_comp_apply, ← enlargedChartTranslate_zero]
    simpa only [zero_add] using B'.splitTorus_smul_enlargedChartTranslate
      B.isMaximalSplitTorus.isSplitSubtorus.1 hφ' y s 0

end Langlands.Geometry.Building.IntegerValuationBuildingData
