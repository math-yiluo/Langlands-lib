import Langlands.Geometry.Building.Admissible.StabilizerTorusStatement
import Langlands.Geometry.Building.Admissible.PointStabilizerModel
import Langlands.GroupScheme.IntegralModel.BoundedSplitSubtorus
import Langlands.GroupScheme.Rational.ParabolicPointConjugation

/-! # Tori through points with nested stabilizers (KP Lemma 14.8.1) -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

namespace IntegerValuationBuildingData

variable {k : Type u} [Field k] {v : Valuation k (WithZero (Multiplicative ℤ))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (B : IntegerValuationBuildingData v G)

/-- The enlarged stabilizer is the norm-one stabilizer of the reduced point. -/
theorem enlargedStabilizer_eq_oneStabilizer (x : B.EnlargedBuilding) :
    B.enlargedStabilizer x = B.oneStabilizer x.1 := by
  ext p
  rw [enlargedStabilizer, MulAction.mem_stabilizer_iff, B.mem_oneStabilizer,
    ← IntegerValuation.realCharacterValuation_ker, MonoidHom.mem_ker]
  change (p • x.1, x.2 - (valuationHom v G p).toAdd) = (x.1, x.2) ↔
    valuationHom v G p = 1 ∧ p • x.1 = x.1
  rw [Prod.mk.injEq, sub_eq_self, toAdd_eq_zero, and_comm]

/-- The character-kernel points of the reference split torus belong to every
norm-one stabilizer of the reference apartment. -/
theorem map_mem_oneStabilizer_of_splitTorusUnit (x : B.Apartment)
    {t : rationalPoints B.S.toGrp} (ht : t ∈ characterValuationKernel v B.S.toGrp) :
    rationalPoints.map B.i t ∈ B.oneStabilizer (B.apartmentMap x) := by
  have hz := IntegerValuation.map_mem_characterValuationKernel v B.centralizer.s ht
  have h := B.map_mem_oneStabilizer hz x
  rwa [← rationalPoints.map_comp_apply, B.centralizer.comp_eq] at h

end IntegerValuationBuildingData

open IntegerValuationBuildingData

section Chart

variable {k : Type u} [Field k] {v : Valuation k (WithZero (Multiplicative ℤ))}
    {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

private theorem transportedTorusUnits_mem_oneStabilizer
    (B : IntegerValuationBuildingData v G) (B' : IntegerValuationBuildingData v H)
    (f : G ⟶ H) (g : rationalPoints G) (x : B.Apartment) (y : B'.ReducedBuilding)
    (hxy : B.oneStabilizer (g • B.apartmentMap x) ≤
      (B'.oneStabilizer y).comap (rationalPoints.map f))
    (t : rationalPoints B.S.toGrp) (ht : t ∈ characterValuationKernel v B.S.toGrp) :
    rationalPoints.map (B.i ≫ (G.innerIso g).hom ≫ f) t ∈ B'.oneStabilizer y := by
  have hg := B.conj_mem_oneStabilizer g (B.map_mem_oneStabilizer_of_splitTorusUnit x ht)
  rw [rationalPoints.map_comp_apply, rationalPoints.map_comp_apply, rationalPoints_map_innerIso]
  exact hxy hg

omit [IsAffineHom H.X.hom] in
private theorem factor_of_pointConjugation
    {S T : CommGroupScheme (Spec (CommRingCat.of k))}
    (a : S.toGrp ⟶ H) (i : T.toGrp ⟶ H) (q c : rationalPoints H) (φ : S ⟶ T)
    (hφ : (a ≫ (H.innerIso q⁻¹).hom) ≫ (H.innerIso c).hom = CommGroupScheme.groupHom φ ≫ i) :
    a = CommGroupScheme.groupHom φ ≫ i ≫ (H.innerIso (q * c⁻¹)).hom := by
  calc
    a = ((a ≫ (H.innerIso q⁻¹).hom) ≫ (H.innerIso c).hom) ≫
        (H.innerIso (q * c⁻¹)).hom := by
      simp only [H.innerIso_mul_hom, H.innerIso_inv_hom, Category.assoc, Iso.hom_inv_id_assoc,
        Iso.inv_hom_id, Category.comp_id]
    _ = _ := by rw [hφ, Category.assoc]

private theorem translatedApartmentMap_of_reduced
    (B' : IntegerValuationBuildingData v H)
    (h : rationalPoints H) (z : B'.Apartment) (y : B'.EnlargedBuilding)
    (hz : h • B'.apartmentMap z = y.1) :
    B'.enlargedTranslatedApartmentMap h (z, h⁻¹ • y.2) = y := by
  exact Prod.ext hz (smul_inv_smul h y.2)

private theorem transportedTorusUnits_le_integralPoints
    (B' : IntegerValuationBuildingData v H) {S : CommGroupScheme (Spec (CommRingCat.of k))}
    (a : S.toGrp ⟶ H) (q : rationalPoints H) (z : B'.Apartment)
    (y : B'.ReducedBuilding) (hz : q • B'.apartmentMap z = y)
    (ha : ∀ t ∈ characterValuationKernel v S.toGrp, rationalPoints.map a t ∈ B'.oneStabilizer y)
    (M : IntegralModel v.valuationSubring k H)
    (hMp : M.integralPoints = B'.oneStabilizer (B'.apartmentMap z)) :
    (characterValuationKernel v S.toGrp).map (rationalPoints.map (a ≫ (H.innerIso q⁻¹).hom)) ≤
      M.integralPoints := by
  refine Subgroup.map_le_iff_le_comap.mpr fun t ht => ?_
  change rationalPoints.map (a ≫ (H.innerIso q⁻¹).hom) t ∈ M.integralPoints
  rw [hMp, rationalPoints.map_comp_apply, rationalPoints_map_innerIso]
  have h := B'.conj_mem_oneStabilizer q⁻¹ (ha t ht)
  rw [← hz, inv_smul_smul] at h
  exact h

private theorem exists_pointConjugator_of_smoothPointModel
    [IsDiscreteValuationRing v.valuationSubring] [HenselianLocalRing v.valuationSubring]
    [IsAlgClosed (IsLocalRing.ResidueField v.valuationSubring)]
    (B' : IntegerValuationBuildingData v H) {S : CommGroupScheme (Spec (CommRingCat.of k))}
    (a : S.toGrp ⟶ H) (ha : IsSplitSubtorus a)
    (q : rationalPoints H) (z : B'.Apartment) (y : B'.ReducedBuilding)
    (hz : q • B'.apartmentMap z = y)
    (hu : ∀ t ∈ characterValuationKernel v S.toGrp, rationalPoints.map a t ∈ B'.oneStabilizer y)
    (M : IntegralModel v.valuationSubring k H) (hM : M.IsSmooth)
    (hMp : M.integralPoints = B'.oneStabilizer (B'.apartmentMap z)) :
    ∃ (c : rationalPoints H) (φ : S ⟶ B'.S),
      a = CommGroupScheme.groupHom φ ≫ B'.i ≫ (H.innerIso (q * c⁻¹)).hom ∧
        (q * c⁻¹) • B'.apartmentMap z = y := by
  have hs : IsSplitSubtorus (a ≫ (H.innerIso q⁻¹).hom) :=
    ⟨ha.1, ha.2.comp_iso (H.innerIso q⁻¹)⟩
  have hb := transportedTorusUnits_le_integralPoints B' a q z y hz hu M hMp
  have hbt : (characterValuationKernel v B'.S.toGrp).map (rationalPoints.map B'.i) ≤
      M.integralPoints := by
    refine Subgroup.map_le_iff_le_comap.mpr fun t ht => ?_
    change rationalPoints.map B'.i t ∈ M.integralPoints
    rw [hMp]
    exact B'.map_mem_oneStabilizer_of_splitTorusUnit z ht
  obtain ⟨c, hc, φ, hφ⟩ := M.exists_integral_conj_factor_of_characterKernel (S := S) (T := B'.S)
    v hM B'.isConnectedReductive _ B'.i hs B'.isMaximalSplitTorus hb hbt
  have hcFix : c⁻¹ • B'.apartmentMap z = B'.apartmentMap z := by
    rw [hMp] at hc
    exact (B'.mem_oneStabilizer.mp ((B'.oneStabilizer _).inv_mem hc)).2
  refine ⟨c, φ, factor_of_pointConjugation a B'.i q c φ hφ, ?_⟩
  rw [mul_smul, hcFix, hz]

end Chart

/-- **KP Lemma 14.8.1.** Nested enlarged stabilizers give compatible maximal
split tori whose enlarged apartments contain the prescribed points. -/
theorem stabilizerTorus : StabilizerTorusStatement.{u} := by
  intro F _ _ _ _ k _ _ _ v hv e he G H _ _ f hf B B' x y hxy g x₀ hx
  let : ValuativeRel k := ValuativeRel.ofValuation v
  let : v.Compatible := Valuation.Compatible.ofValuation v
  obtain ⟨hH, hres⟩ :=
    MaximalUnramified.valuationSubring_henselian_and_residue_isAlgClosed_of_pow F k v e he
  let : IsDiscreteValuationRing v.valuationSubring :=
    Langlands.FieldTheory.integerValuationSubring_isDiscreteValuationRing v hv
  obtain ⟨q, z, hz⟩ := B'.exists_smul_apartmentMap y.1
  obtain ⟨M, hM, hMp⟩ := MaximalUnramified.exists_smoothPointModel F k v hv e he B' z
  rw [← hx, B.enlargedStabilizer_eq_oneStabilizer, B'.enlargedStabilizer_eq_oneStabilizer] at hxy
  let a : B.S.toGrp ⟶ H := B.i ≫ (G.innerIso g).hom ≫ f
  have ha : IsSplitSubtorus a := by
    refine ⟨B.isMaximalSplitTorus.1.1, ?_⟩
    simpa only [a, Category.assoc] using
      (B.isMaximalSplitTorus.1.2.comp_iso (G.innerIso g)).comp hf
  obtain ⟨c, φ, hφ, hred⟩ := exists_pointConjugator_of_smoothPointModel
    (S := B.S) B' a ha q z y.1 hz
    (transportedTorusUnits_mem_oneStabilizer B B' f g x₀.1 y.1 hxy) M hM hMp
  exact ⟨q * c⁻¹, φ, (z, (q * c⁻¹)⁻¹ • y.2), hφ,
    translatedApartmentMap_of_reduced B' (q * c⁻¹) z y hred⟩

end Langlands.Geometry.Building
