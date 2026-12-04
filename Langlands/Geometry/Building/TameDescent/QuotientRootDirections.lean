import Langlands.BruhatTits.IntegralModels.FacetRootDatum
import Langlands.BruhatTits.IntegralModels.HenselianIntegralOppositeFactors
import Langlands.BruhatTits.IntegralModels.IntegralRootPerfectLifting
import Langlands.BruhatTits.IntegralModels.IntegralTorusRootSupport
import Langlands.Geometry.Building.AffineSimpleFixedAdmissible
import Langlands.Geometry.Building.IncidentCocharacterFacet
import Langlands.Geometry.Building.IntegerBuildingFacetOrder
import Langlands.GroupScheme.Rational.ParabolicPointConjugation

/-! # Quotient roots and directions fixed by an integral model -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Geometry.Building

namespace Langlands.BruhatTits.IntegralModels

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [PerfectField (IsLocalRing.ResidueField R)]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
    {v : Valuation K (WithZero (Multiplicative ℤ))}
    (B : IntegerValuationBuildingData v H) (g : rationalPoints H)
    {D : RelativeComponentModelData R K H} {Ω : Set B.Apartment}
    (hfix : D.neutral.integralPoints ≤ B.pointwiseFixer (B.translatedApartmentMap g '' Ω))
    (T : IntegralTorusData D B.S (B.i ≫ (H.innerIso g).hom))
    (hT : IsSplitTorus T.torus.toGrp)
    (Q : SpecialFibreQuotientData D) (hQ : Q.IsReductiveQuotient)

include hfix hQ

set_option maxHeartbeats 1500000 in
/-- A root of the reductive special-fibre quotient specializes from a generic
root whose form kills the differences of points fixed by the neutral model. -/
theorem exists_rootForm_eq_zero_of_quotientRoot {a : characterLattice B.S}
    (ha : T.characterSpecialization hT a ∈
      relativeRoots (T.specialFibreInclusion ≫ Q.projection)) :
    ∃ haroot : a ∈ relativeRoots B.i, ∀ x ∈ Ω, ∀ z ∈ Ω,
      rootForm B.i ⟨a, haroot⟩ (z -ᵥ x) = 0 := by
  obtain ⟨b, hb, hba⟩ := T.relativeRoots_quotient_subset_image hT Q hQ ha
  have ha' : a ∈ relativeRoots (B.i ≫ (H.innerIso g).hom) := by
    have h := (T.characterSpecialization hT).injective hba
    exact h ▸ hb
  have haroot : a ∈ relativeRoots B.i := by
    have h := (roots_mem_of_transport_iff (Iso.refl B.S) (H.innerIso g)
      (j := B.i ≫ (H.innerIso g).hom)
      (by change _ = 𝟙 _ ≫ _; rw [Category.id_comp]) a).mp
    apply h
    simpa only [relativeRoots, characterLattice.congr_apply, Iso.refl_inv,
      Category.id_comp] using ha'
  let α : relativeRoots B.i := ⟨a, haroot⟩
  obtain ⟨s, hsroot, _, hsout, hsoutgen⟩ :=
    T.exists_integral_root_point_outside_nsmul_of_perfectResidue hT Q hQ ha
      (show 2 ≤ (2 : ℕ) by rfl)
  let u := rationalPoints.map (H.innerIso g).inv (D.neutral.integralPointMap s)
  have hueq : rationalPoints.map (H.innerIso g).hom u =
      D.neutral.integralPointMap s := by
    simp only [u, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
      Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  have huroot : u ∈ B.rootGroup α := by
    have h := RelativeRoot.comp_mem_subgroup (B.i ≫ (H.innerIso g).hom) a
      (H.innerIso g).inv hsroot
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
    exact h
  have hu1 : u ≠ 1 := by
    intro h
    apply hsoutgen
    rw [← hueq, h, map_one]
    exact (rootGroupPoints (B.i ≫ (H.innerIso g).hom) (2 • a)).one_mem
  have huint : rationalPoints.map (H.innerIso g).hom u ∈ D.neutral.integralPoints :=
    hueq.symm ▸ (show D.neutral.integralPointMap s ∈ D.neutral.integralPoints from ⟨s, rfl⟩)
  have hunotpos : rationalPoints.map (H.innerIso g).hom u ∉ Q.positivePoints := by
    intro h
    rw [hueq] at h
    obtain ⟨s', hs', hs'eq⟩ := h
    have hss' : s' = s := D.neutral.integralPointMap_injective hs'eq
    subst s'
    have hsone : Q.reductiveReduction s = 1 := by
      rw [← MonoidHom.mem_ker, Q.ker_reductiveReduction hQ.2.1]
      exact hs'
    apply hsout
    change Q.reductiveReduction s ∈ _
    rw [hsone]
    exact ((RelativeRoot.subgroup (T.specialFibreInclusion ≫ Q.projection)
      (2 • T.characterSpecialization hT a)).carrier _).one_mem
  obtain ⟨p, hp⟩ := B.hasOppositeFactorPairs α α.property u huroot hu1
  have hp' := hp.map (H.innerIso g).hom rfl
  have hu1' : rationalPoints.map (H.innerIso g).hom u ≠ 1 := by
    rw [rationalPoints_map_innerIso, MulEquiv.coe_toMonoidHom]
    intro h
    apply hu1
    apply (MulAut.conj g).injective
    rw [h, map_one]
  have hpint := T.integral_oppositeFactors_of_not_mem_positivePoints hT Q hQ
    B.isConnectedReductive (B.isMaximalSplitTorus.comp_iso (H.innerIso g))
    ha' (hueq.symm ▸ hsroot) hu1' huint hp' hunotpos
  have hrefint : rationalPoints.map (H.innerIso g).hom (B.reflectionElement hp) ∈
      D.neutral.integralPoints := by
    rw [IntegerValuationBuildingData.coe_reflectionElement, map_mul, map_mul]
    exact D.neutral.integralPoints.mul_mem
      (D.neutral.integralPoints.mul_mem hpint.1 huint) hpint.2
  have hwall (x : B.Apartment) (hx : x ∈ Ω) : B.reflectionFunctional α u x = 0 := by
    have hxfix := B.apartment.mem_pointwiseFixer.mp (hfix hrefint)
      (B.translatedApartmentMap g x) ⟨x, hx, rfl⟩
    change rationalPoints.map (H.innerIso g).hom (B.reflectionElement hp) •
      (g • B.apartmentMap x) = g • B.apartmentMap x at hxfix
    rw [rationalPoints_map_innerIso, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      mul_smul, mul_smul, inv_smul_smul, B.normalizer_smul_apartmentMap] at hxfix
    have hnx := B.translatedApartmentMap_injective B.apartmentMap_injective g hxfix
    change B.apartment.normalizerAffineEquiv (B.reflectionElement hp) x = x at hnx
    rwa [B.normalizerAffineEquiv_reflectionElement huroot hu1 hp,
      AffineRootSystem.affineReflection_apply_eq_self_iff] at hnx
  refine ⟨haroot, fun x hx z hz => ?_⟩
  change (B.reflectionFunctional α u).linear (z -ᵥ x) = 0
  rw [AffineMap.linear_apply_vsub, hwall z hz, hwall x hx, vsub_eq_sub, sub_self]

/-- A positive segment in the model's fixed subset makes the corresponding
specialized cocharacter pair trivially with every reductive quotient root. -/
theorem latticePairing_specialization_eq_zero_of_step
    {x : B.Apartment} (hx : x ∈ Ω) {ν : cocharacterLattice B.S}
    {ε : ℝ} (hε : 0 < ε) (hz : ε • B.cocharacterDirection ν +ᵥ x ∈ Ω)
    {a : characterLattice T.specialFibre}
    (ha : a ∈ relativeRoots (T.specialFibreInclusion ≫ Q.projection)) :
    latticePairing T.specialFibre a (T.cocharacterSpecialization hT ν) = 0 := by
  obtain ⟨b, rfl⟩ := (T.characterSpecialization hT).surjective a
  obtain ⟨hb, hzero⟩ := exists_rootForm_eq_zero_of_quotientRoot B g hfix T hT Q hQ ha
  have h := hzero x hx _ hz
  rw [vadd_vsub, map_smul, B.rootForm_cocharacterDirection, smul_eq_mul] at h
  rw [T.latticePairing_specialization]
  exact_mod_cast (mul_eq_zero.mp h).resolve_left hε.ne'

end Langlands.BruhatTits.IntegralModels
