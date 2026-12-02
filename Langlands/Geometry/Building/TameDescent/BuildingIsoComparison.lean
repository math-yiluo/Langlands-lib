import Langlands.Geometry.Building.CrossTorusBuildingComparison
import Langlands.Geometry.Building.CrossTorusCentralizerCompatibility
import Langlands.Geometry.Building.FullValidity.DatumTransport.Building
import Langlands.Geometry.Building.FullValidity.InnerBuildingComparison
import Langlands.Geometry.Building.OmegaCompatibleApartmentUniquenessProof
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof

/-! # Building comparison along a group isomorphism -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building.ValuationBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- A comparison along `f : G ≅ H`, including the maximal split torus and affine chart of
its image of the source base apartment. -/
structure IsoComparison (B : ValuationBuildingData G) (C : ValuationBuildingData H)
    (f : G ≅ H) where
  /-- The comparison of the reduced buildings. -/
  equiv : B.ReducedBuilding ≃ C.ReducedBuilding
  /-- The comparison intertwines the rational-point actions along `f`. -/
  isEquivariantBuildingIso : IsEquivariantBuildingIso B C (rationalPoints.map f.hom) equiv
  /-- Its inverse is a building isomorphism. -/
  isBuildingIso_symm : IsBuildingIso C B equiv.symm
  /-- The target apartment is this translate of the target base apartment. -/
  target : rationalPoints H
  /-- The source split torus is identified with the target split torus in the given charts. -/
  torus : B.S ≅ C.S
  /-- The affine comparison in these charts. -/
  chart : B.Apartment ≃ᵃ[ℝ] C.Apartment
  /-- The torus identification represents `f` in the given charts. -/
  torus_eq : CommGroupScheme.groupHom torus.hom ≫ C.i ≫ (H.innerIso target).hom = B.i ≫ f.hom
  /-- The affine map represents `equiv` in the given charts. -/
  chart_eq : ∀ x, equiv (B.apartmentMap x) = C.translatedApartmentMap target (chart x)
  /-- The affine derivative is induced by the torus identification on real cocharacters. -/
  linear_eq : chart.linear.toLinearMap.comp (rootAnnihilator B.i).mkQ =
    (rootAnnihilator C.i).mkQ.comp (cocharacterMapReal torus.hom)

/-- Construct the comparison by transporting the source apartment class through a conjugate
of `f` that matches the two split tori, then undoing the conjugation on the target building. -/
def isoComparison (B : ValuationBuildingData G) (C : ValuationBuildingData H)
    (f : G ≅ H) : B.IsoComparison C f := by
  classical
  apply Classical.choice
  obtain ⟨k, e, he⟩ := (maximalSplitTorusConjugacy F H C.isConnectedReductive).1
    B.S C.S (B.i ≫ f.hom) C.i (B.isMaximalSplitTorus.comp_iso f) C.isMaximalSplitTorus
  let s : B.S ≅ C.S :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  let p := f ≪≫ H.innerIso k
  have hs : B.i ≫ p.hom = CommGroupScheme.groupHom s.hom ≫ C.i := by
    rw [Iso.trans_hom, ← Category.assoc]
    exact he
  have hEq : B.apartment.transport s p hs = C.apartment :=
    omegaCompatibleApartmentUniqueness F H C.isConnectedReductive C.S C.i C.isMaximalSplitTorus
      C.centralizer _ _
      (B.isOmegaCompatible.transport_basedIso B.centralizer C.centralizer s p hs)
      C.isOmegaCompatible
  obtain ⟨x₀, hx₀⟩ := (B.apartment.transport_eq_iff_exists_mem s p hs C.apartment).mp hEq
  let a := B.apartment.apartmentTransportAffineEquivOfMem s p hs C.apartment x₀ hx₀
  let Φ := B.apartment.reducedBuildingTransportEquivOfMem s p hs C.apartment x₀ hx₀
  have hchart (q : rationalPoints G) (x : B.Apartment) :
      Φ (B.translatedApartmentMap q x) =
        C.translatedApartmentMap (DatumTransport.pointsEquiv p q) (a x) := by
    change Φ (q • B.apartment.apartmentMap x) =
      rationalPoints.map p.hom q • C.apartment.apartmentMap (a x)
    rw [KPApartmentData.reducedBuildingTransportEquivOfMem_smul,
      KPApartmentData.reducedBuildingTransportEquivOfMem_apartmentMap]
  have hroots : AffineRootSystem.transportedRoots a B.affineRoots = C.affineRoots :=
    B.apartment.transported_affineRoots_of_mem s p hs C.apartment x₀ hx₀
  have hΦ := isBuildingIso_of_chart Φ (DatumTransport.pointsEquiv p) a hchart hroots
  have hinv := isBuildingIso_symm_of_chart Φ (DatumTransport.pointsEquiv p) a hchart hroots
  refine ⟨{ equiv := Φ.trans (MulAction.toPerm k⁻¹)
            isEquivariantBuildingIso := ⟨hΦ.trans (isBuildingIso_smul C k⁻¹), ?_⟩
            isBuildingIso_symm := ?_
            target := k⁻¹
            torus := s
            chart := a
            torus_eq := ?_
            chart_eq := ?_
            linear_eq := ?_ }⟩
  · intro q y
    have hp : rationalPoints.map p.hom q = k * rationalPoints.map f.hom q * k⁻¹ := by
      change (q ≫ f.hom.hom.hom) ≫ (H.innerIso k).hom.hom.hom = _
      rw [comp_innerIso_hom, constantPoint_self]
      rfl
    change k⁻¹ • Φ (q • y) = rationalPoints.map f.hom q • (k⁻¹ • Φ y)
    rw [KPApartmentData.reducedBuildingTransportEquivOfMem_smul, hp, mul_smul, mul_smul,
      inv_smul_smul]
  · convert (isBuildingIso_smul C k).trans hinv using 1
    ext y
    simp
  · rw [← Category.assoc, ← hs, Iso.trans_hom, Category.assoc, Category.assoc,
      H.innerIso_inv_hom, Iso.hom_inv_id, Category.comp_id]
  · intro x
    change k⁻¹ • Φ (B.apartment.apartmentMap x) = k⁻¹ • C.apartment.apartmentMap (a x)
    rw [KPApartmentData.reducedBuildingTransportEquivOfMem_apartmentMap]
  · change a.linear.toLinearMap.comp (rootAnnihilator B.i).mkQ = _
    rw [KPApartmentData.apartmentTransportAffineEquivOfMem_linear]
    rfl

variable {B : ValuationBuildingData G} {C : ValuationBuildingData H} {f : G ≅ H}

/-- The comparison has the same affine coordinates on each translated chart. -/
theorem IsoComparison.translatedApartmentMap (c : B.IsoComparison C f) (g : rationalPoints G)
    (x : B.Apartment) :
    c.equiv (B.translatedApartmentMap g x) =
      C.translatedApartmentMap (rationalPoints.map f.hom g * c.target) (c.chart x) := by
  rw [ValuationBuildingData.translatedApartmentMap, c.isEquivariantBuildingIso.2, c.chart_eq,
    ValuationBuildingData.translatedApartmentMap_mul]

end Langlands.Geometry.Building.ValuationBuildingData
