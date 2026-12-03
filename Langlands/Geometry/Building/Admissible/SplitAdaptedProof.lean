import Langlands.Geometry.Building.Admissible.SplitAdaptedFiltration
import Langlands.Geometry.Building.Admissible.SplitAdaptedNormalizer
import Langlands.Geometry.Building.Admissible.SplitAdaptedStatement
import Langlands.Geometry.Building.Admissible.StabilizerTorusProof
import Langlands.Geometry.Building.BuildingSpecialPointComparison
import Langlands.GroupScheme.Rational.CentralTorusFixedness

/-! # Adapted pairs for split groups -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

namespace IntegerValuationBuildingData

variable {k : Type u} [Field k] {v : Valuation k (WithZero (Multiplicative ℤ))}
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (B : IntegerValuationBuildingData v G) (B' : IntegerValuationBuildingData v H)

private theorem isAdaptedChart_base_of_nested_stabilizers
    (hv : Function.Surjective v) (hG : IsMaximalTorus B.i) (hH : IsMaximalTorus B'.i)
    {f : G ⟶ H} {φ : B.S ⟶ B'.S}
    (hφ : B.i ≫ f = CommGroupScheme.groupHom φ ≫ B'.i)
    (x : B.EnlargedApartment) (y : B'.EnlargedApartment)
    (hx : AffineRootSystem.IsSpecialPoint B.affineRoots x.1)
    (hK : B.enlargedStabilizer (B.enlargedTranslatedApartmentMap 1 x) ≤
      (B'.enlargedStabilizer (B'.enlargedTranslatedApartmentMap 1 y)).comap (rationalPoints.map f)) :
    IsAdaptedChart B B' f 1 x 1 φ y := by
  have hunit : ∃ t : kˣ, IntegerValuation.order v t = 1 := by
    simpa using IntegerValuation.exists_order_eq_int v hv 1
  have hφ' : IsChartTorusMap B B' f 1 1 φ := by
    simpa only [IsChartTorusMap, innerIso_one_hom, Category.id_comp, Category.comp_id] using hφ
  have hmove (n : normalizerPoints B.i) :=
    B.normalizer_displacement_of_nested_stabilizers B' hunit hG hφ' x y hx hK n
  have hequiv (n : normalizerPoints B.i) (w w' : V B.S)
      (hw : n • (B.enlargedTranslation w +ᵥ x) = B.enlargedTranslation w' +ᵥ x) :
      rationalPoints.map f (n : rationalPoints G) • B'.enlargedChartTranslate 1 φ y w =
        B'.enlargedChartTranslate 1 φ y w' := by
    obtain ⟨u, hux, huy⟩ := hmove n
    have hww : u + n • w = w' := B.enlargedTranslation_injective (vadd_right_cancel x (by
      calc
        B.enlargedTranslation (u + n • w) +ᵥ x =
            B.enlargedTranslation (n • w) +ᵥ (B.enlargedTranslation u +ᵥ x) := by
          rw [map_add, add_comm, add_vadd]
        _ = n • (B.enlargedTranslation w +ᵥ x) := by
          rw [B.normalizer_smul_enlarged_vadd, hux]
        _ = _ := hw))
    rw [B.normalizer_smul_enlargedChartTranslate B' hunit hφ' n y u huy w, hww]
  have hKred : B.oneStabilizer (B.apartmentMap x.1) ≤
      (B'.oneStabilizer (B'.apartmentMap y.1)).comap (rationalPoints.map f) := by
    simpa only [enlargedStabilizer_eq_oneStabilizer, enlargedTranslatedApartmentMap, one_smul]
      using hK
  refine ⟨hφ', ?_, ?_, ?_⟩
  · intro n
    obtain ⟨u, _, hu⟩ := hmove n
    exact ⟨u, by simpa only [one_mul, inv_one, mul_one] using hu⟩
  · intro n w w' hw
    simpa only [one_mul, inv_one, mul_one] using hequiv n w w' hw
  · intro w q hq
    let xw := B.enlargedTranslation w +ᵥ x
    let yw := B'.enlargedTranslation (cocharacterMapReal φ w) +ᵥ y
    have hsharp : B.sharpFixer {xw.1} ≤ (B'.sharpFixer {yw.1}).comap (rationalPoints.map f) :=
      iSup_le fun a => by
        rw [B.apartment.rootFixer_singleton]
        exact B.filtration_le_comap_sharpFixer_of_special B' hv hG hH hφ x.1 y.1 hx hKred a w
    have hq' : q ∈ B.oneStabilizer (B.apartmentMap xw.1) := by
      simpa only [enlargedStabilizer_eq_oneStabilizer, enlargedTranslatedApartmentMap, one_smul]
        using hq
    obtain ⟨hq1, hqx⟩ := B.mem_oneStabilizer.mp hq'
    obtain ⟨n, hnx, p, hp, rfl⟩ :=
      (ApartmentQuotient.mem_stabilizer_apartment_iff B.apartment.sharpFixerFamily xw.1 q).mp
        (MulAction.mem_stabilizer_iff.mpr hqx)
    have hp1 := B.sharpFixer_le_characterValuationKernel {xw.1} hp
    have hn1 : (n : rationalPoints G) ∈ characterValuationKernel v G := by
      have h := (characterValuationKernel v G).mul_mem
        ((characterValuationKernel v G).inv_mem hp1) hq1
      rwa [inv_mul_cancel_left] at h
    have hnval : valuationHom v G (n : rationalPoints G) = 1 := by
      apply MonoidHom.mem_ker.mp
      change (n : rationalPoints G) ∈ (IntegerValuation.realCharacterValuation v G).ker
      rwa [IntegerValuation.realCharacterValuation_ker]
    have hnfix : n • xw = xw := by
      refine Prod.ext hnx ?_
      change xw.2 - (valuationHom v G (n : rationalPoints G)).toAdd = xw.2
      rw [hnval, toAdd_one, sub_zero]
    have hpfix : rationalPoints.map f p • B'.enlargedChartTranslate 1 φ y w =
        B'.enlargedChartTranslate 1 φ y w := by
      apply MulAction.mem_stabilizer_iff.mp
      change rationalPoints.map f p ∈ B'.enlargedStabilizer (B'.enlargedTranslatedApartmentMap 1 yw)
      rw [B'.enlargedStabilizer_eq_oneStabilizer]
      simpa only [enlargedTranslatedApartmentMap, one_smul] using
        B'.sharpFixer_le_oneStabilizer yw.1 (hsharp hp)
    change rationalPoints.map f (p * (n : rationalPoints G)) •
        B'.enlargedChartTranslate 1 φ y w = B'.enlargedChartTranslate 1 φ y w
    rw [map_mul, mul_smul, hequiv n w w hnfix, hpfix]

/-- In compatible split charts, nesting at a special source point gives all three
adapted-chart conditions. -/
theorem isAdaptedChart_of_nested_stabilizers
    (hv : Function.Surjective v) (hG : IsMaximalTorus B.i) (hH : IsMaximalTorus B'.i)
    {f : G ⟶ H} {g : rationalPoints G} {h : rationalPoints H} {φ : B.S ⟶ B'.S}
    (hφ : IsChartTorusMap B B' f g h φ)
    (x : B.EnlargedApartment) (y : B'.EnlargedApartment)
    (hx : AffineRootSystem.IsSpecialPoint B.affineRoots x.1)
    (hK : B.enlargedStabilizer (B.enlargedTranslatedApartmentMap g x) ≤
      (B'.enlargedStabilizer (B'.enlargedTranslatedApartmentMap h y)).comap (rationalPoints.map f)) :
    IsAdaptedChart B B' f g x h φ y := by
  let f₀ := (G.innerIso g).hom ≫ f ≫ (H.innerIso h⁻¹).hom
  have hφ₀ : B.i ≫ f₀ = CommGroupScheme.groupHom φ ≫ B'.i := by
    change B.i ≫ (G.innerIso g).hom ≫ f =
      CommGroupScheme.groupHom φ ≫ B'.i ≫ (H.innerIso h).hom at hφ
    calc
      B.i ≫ f₀ = (B.i ≫ (G.innerIso g).hom ≫ f) ≫ (H.innerIso h⁻¹).hom := by
        simp only [f₀, Category.assoc]
      _ = _ := by
        rw [hφ]
        simp only [Category.assoc, innerIso_inv_hom, Iso.hom_inv_id, Category.comp_id]
  have hmap (p : rationalPoints G) :
      rationalPoints.map f (g * p * g⁻¹) = h * rationalPoints.map f₀ p * h⁻¹ := by
    simp only [f₀, rationalPoints.map_comp_apply, rationalPoints_map_innerIso,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    group
  have hsource (p : rationalPoints G) (z : B.EnlargedApartment) :
      g * p * g⁻¹ ∈ B.enlargedStabilizer (B.enlargedTranslatedApartmentMap g z) ↔
        p ∈ B.enlargedStabilizer (B.enlargedTranslatedApartmentMap 1 z) := by
    simp only [enlargedStabilizer, MulAction.mem_stabilizer_iff, enlargedTranslatedApartmentMap,
      mul_smul, inv_smul_smul, smul_left_cancel_iff, one_smul]
  have htarget (p : rationalPoints G) (z z' : B'.EnlargedApartment) :
      rationalPoints.map f (g * p * g⁻¹) • B'.enlargedTranslatedApartmentMap h z =
        B'.enlargedTranslatedApartmentMap h z' ↔
      rationalPoints.map f₀ p • B'.enlargedTranslatedApartmentMap 1 z =
        B'.enlargedTranslatedApartmentMap 1 z' := by
    simp only [hmap, enlargedTranslatedApartmentMap, mul_smul, inv_smul_smul, smul_left_cancel_iff,
      one_smul]
  have hK₀ : B.enlargedStabilizer (B.enlargedTranslatedApartmentMap 1 x) ≤
      (B'.enlargedStabilizer (B'.enlargedTranslatedApartmentMap 1 y)).comap (rationalPoints.map f₀) :=
    fun p hp => (htarget p y y).mp (MulAction.mem_stabilizer_iff.mp (hK ((hsource p x).mpr hp)))
  have had := B.isAdaptedChart_base_of_nested_stabilizers B' hv hG hH hφ₀ x y hx hK₀
  refine ⟨hφ, ?_, ?_, ?_⟩
  · intro n
    obtain ⟨u, hu⟩ := had.normalizer_orbit n
    refine ⟨u, (htarget (n : rationalPoints G) y _).mpr ?_⟩
    simpa only [one_mul, inv_one, mul_one, enlargedChartTranslate] using hu
  · intro n w w' hw
    apply (htarget (n : rationalPoints G) _ _).mpr
    simpa only [one_mul, inv_one, mul_one, enlargedChartTranslate] using
      had.normalizer_equivariant n w w' hw
  · intro w q hq
    let p := g⁻¹ * q * g
    have hp : g * p * g⁻¹ = q := by
      dsimp only [p]
      group
    rw [← hp] at hq ⊢
    apply (htarget p _ _).mpr
    exact had.stabilizer_le w ((hsource p _).mp hq)

end IntegerValuationBuildingData

open IntegerValuationBuildingData

/-- Kaletha–Prasad Lemma 14.8.2 for the enlarged buildings of split groups. -/
theorem splitAdapted : SplitAdaptedStatement.{u} := by
  intro F _ _ _ _ ℓ _ _ _ vℓ hv e he G H _ _ f hf B B' hG hH A aG ha
  have htorus := stabilizerTorus F ℓ vℓ hv e he G H f hf B B'
  have hadapt (x : B.EnlargedBuilding) (y : B'.EnlargedBuilding)
      (hx : B.apartment.IsSpecialBuildingPoint x.1) (hy : y ∈ B'.enlargedTorusLocus (aG ≫ f))
      (hK : B.enlargedStabilizer x ≤ (B'.enlargedStabilizer y).comap (rationalPoints.map f)) :
      IsAdaptedPair B B' f aG x y := by
    refine ⟨hy, ?_⟩
    intro g x₀ hx₀
    obtain ⟨h, φ, y₀, hφ, hy₀⟩ := htorus x y hK g x₀ hx₀
    have hxg : g • B.apartmentMap x₀.1 = x.1 := congrArg Prod.fst hx₀
    have hx₀' : AffineRootSystem.IsSpecialPoint B.affineRoots x₀.1 := by
      apply (B.apartment.isSpecialBuildingPoint_apartmentMap_iff x₀.1).mp
      have hs := KPApartmentData.IsSpecialBuildingPoint.smul B.apartment hx g⁻¹
      rwa [← hxg, inv_smul_smul] at hs
    exact ⟨h, φ, y₀, hy₀, B.isAdaptedChart_of_nested_stabilizers B' hv hG hH hφ x₀ y₀ hx₀'
      (by rwa [hx₀, hy₀])⟩
  refine ⟨hadapt, ?_⟩
  obtain ⟨x, y, hx, hK⟩ := B.exists_special_pair_with_nested_stabilizers B' hv hG hH f
  obtain ⟨g, z, hz⟩ := B.exists_smul_apartmentMap x.1
  let x₀ : B.EnlargedApartment := (z, g⁻¹ • x.2)
  have hx₀ : B.enlargedTranslatedApartmentMap g x₀ = x :=
    Prod.ext hz (smul_inv_smul g x.2)
  obtain ⟨h, φ, y₀, hφ, hy₀⟩ := htorus x y hK g x₀ hx₀
  obtain ⟨ψ, hψ, -, -⟩ := ha.exists_commFactor_of_isMaximalSplitTorus B.isMaximalSplitTorus
  refine ⟨x, y, hadapt x y hx ⟨h, ψ ≫ φ, ?_, y₀, hy₀⟩ hK⟩
  calc
    aG ≫ f = CommGroupScheme.groupHom ψ ≫ B.i ≫ (G.innerIso g).hom ≫ f := by
      rw [← Category.assoc (CommGroupScheme.groupHom ψ) B.i, hψ, ← Category.assoc,
        ha.isCentralSplitTorus.isCentral.comp_innerIso_hom]
    _ = _ := by
      rw [show B.i ≫ (G.innerIso g).hom ≫ f =
        CommGroupScheme.groupHom φ ≫ B'.i ≫ (H.innerIso h).hom from hφ]
      change _ = (CommGroupScheme.groupHom ψ ≫ CommGroupScheme.groupHom φ) ≫ _
      simp only [Category.assoc]

end Langlands.Geometry.Building
