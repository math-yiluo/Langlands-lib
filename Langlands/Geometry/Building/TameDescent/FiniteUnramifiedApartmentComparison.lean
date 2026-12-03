import Langlands.Geometry.Building.TameDescent.FiniteUnramifiedActionRestriction
import Langlands.Geometry.Building.TameDescent.FiniteUnramifiedApartmentTranslation
import Langlands.Geometry.Building.TameDescent.UnitFixedFiniteApartment

/-! # The apartments of the finite unramified descent map -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building.KPBuildingDatum

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {D : KPBuildingDatum G}

private theorem UnramifiedFixedBuildingData.emb_apartmentMap_lineMap
    (P : D.UnramifiedFixedBuildingData) (x y : D.base.Apartment) (t : Set.Icc (0 : ℝ) 1) :
    P.emb (D.base.apartmentMap (AffineMap.lineMap x y (t : ℝ))) =
      P.upper.apartment.chosenSegmentPoint
        (P.upper.hasCommonApartments (MaximalUnramified.exists_order_eq_one F))
        (P.emb (D.base.apartmentMap x)) (P.emb (D.base.apartmentMap y)) t := by
  obtain ⟨T, i, f, hT⟩ := (P.apartments 1).1
  obtain ⟨h, _, a, _, _, ha, _, _, _⟩ := (P.apartments 1).2 T i f hT
  have hmap (z : D.base.Apartment) : P.emb (D.base.apartmentMap z) =
      h • P.upper.apartmentMap (a z) := by
    rw [← D.base.toValuationBuildingData.translatedApartmentMap_one z, ha]
    rfl
  rw [hmap, hmap x, hmap y, a.apply_lineMap,
    P.upper.apartment.chosenSegmentPoint_smul_apartmentMap
      P.upper.isConnectedReductive P.upper.isMaximalSplitTorus]

variable {l : Type u} [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l] [Algebra F l]
  [finiteAlgebra : Algebra l (inertiaFixedField F)] [IsScalarTower F l (inertiaFixedField F)]
  [upperAlgebra : Algebra (inertiaFixedField l) (inertiaFixedField F)]
  [upperTower : @IsScalarTower l (inertiaFixedField l) (inertiaFixedField F)
    inferInstance upperAlgebra.toSMul finiteAlgebra.toSMul]
  {D' : KPBuildingDatum (baseChanged F l G)}
  {P : D.UnramifiedFixedBuildingData} {Q : D'.UnramifiedFixedBuildingData}

/-- The finite embedding is affine in a chart containing the extended base
split torus, with linear part induced by that torus factorization. -/
theorem UpperBuildingComparison.exists_affine_apartment (C : UpperBuildingComparison P Q)
    (hD' : D'.SatisfiesGroupAxioms) (hval : IsRamificationIndex F l 1)
    (b : D.base.ReducedBuilding → D'.base.ReducedBuilding)
    (hb : ∀ x, C.equiv (Q.emb (b x)) = P.emb x)
    (heq : ∀ (g : rationalPoints G) x, b (g • x) = rationalExtend F l G g • b x)
    (x₀ : D.base.Apartment)
    (hfix : IsFixedByUnramifiedTorusUnits l ((GroupScheme.baseChange (baseMap F l)).map D.base.i)
      (Q.emb (b (D.base.apartmentMap x₀)))) :
    ∃ (h : rationalPoints (baseChanged F l G))
      (f : (CommGroupScheme.baseChange (baseMap F l)).obj D.base.S ⟶ D'.base.S)
      (a : D.base.Apartment →ᵃ[ℝ] D'.base.Apartment),
      CommGroupScheme.groupHom f ≫ D'.base.i ≫ ((baseChanged F l G).innerIso h).hom =
          (GroupScheme.baseChange (baseMap F l)).map D.base.i ∧
        (∀ x, b (D.base.apartmentMap x) = D'.base.translatedApartmentMap h (a x)) ∧
        a.linear.comp (rootAnnihilator D.base.i).mkQ =
          (rootAnnihilator D'.base.i).mkQ.comp ((cocharacterMapReal f).comp
            (splitCocharacterBaseChange (K := l) D.base.S
              D.base.isMaximalSplitTorus.isSplitSubtorus.1).toLinearMap) := by
  let B := D.base.toValuationBuildingData
  let B' := D'.base.toValuationBuildingData
  let i := (GroupScheme.baseChange (baseMap F l)).map B.i
  have hi : IsSplitSubtorus
      (T := (CommGroupScheme.baseChange (baseMap F l)).obj B.S) i :=
    ⟨B.isMaximalSplitTorus.1.1.baseChange (baseMap F l),
      B.isMaximalSplitTorus.1.2.baseChange (baseMap F l)⟩
  let z : D'.base.ReducedBuilding := b (D.base.apartmentMap x₀)
  have hz : IsFixedByUnramifiedTorusUnits l i (Q.emb z) := hfix
  obtain ⟨h, f, y₀, hf, hxy⟩ := UnramifiedFixedBuildingData.exists_containing_split_torus_chart
    (k := l) (G := baseChanged F l G) (D := D') Q hD'
    (S := (CommGroupScheme.baseChange (baseMap F l)).obj B.S) i hi z hz
  let q := (rootAnnihilator B'.i).mkQ.comp ((cocharacterMapReal f).comp
    (splitCocharacterBaseChange (K := l) B.S B.isMaximalSplitTorus.1.1).toLinearMap)
  have hseg {x x' : B.Apartment} {y y' : B'.Apartment}
      (hx : b (B.apartmentMap x) = B'.translatedApartmentMap h y)
      (hx' : b (B.apartmentMap x') = B'.translatedApartmentMap h y')
      (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      b (B.apartmentMap (AffineMap.lineMap x x' t)) =
        B'.translatedApartmentMap h (AffineMap.lineMap y y' t) := by
    let s : Set.Icc (0 : ℝ) 1 := ⟨t, ht⟩
    apply Q.injective
    apply C.equiv.injective
    change C.equiv (Q.emb (b (D.base.apartmentMap (AffineMap.lineMap x x' (s : ℝ))))) =
      (fun z => C.equiv (Q.emb z)) (D'.base.translatedApartmentMap h (AffineMap.lineMap y y' (s : ℝ)))
    rw [hb, P.emb_apartmentMap_lineMap x x' s, C.equiv_emb_translated_lineMap h y y' s,
      ← hb (B.apartmentMap x), ← hb (B.apartmentMap x'), hx, hx']
  have hinj := B'.translatedApartmentMap_injective
    hD'.affineRootSystem.compatibleApartmentFacets.injective h
  obtain ⟨a, ha, hlin⟩ := exists_affine_of_apartmentTranslations (rootAnnihilator B.i) q
    (fun x => b (B.apartmentMap x)) (B'.translatedApartmentMap h) hinj x₀ y₀ hxy.symm
    (fun hx hx' t ht => hseg hx hx' t ht)
    (fun c {_ _} hxy => B.finiteUnramified_cocharacterTranslation B' b heq hval h f hf c hxy)
  exact ⟨h, f, a, hf, ha, hlin⟩

end Langlands.Geometry.Building.KPBuildingDatum
