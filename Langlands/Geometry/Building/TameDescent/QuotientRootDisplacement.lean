import Langlands.BruhatTits.IntegralModels.HenselianIntegralOppositeFactors
import Langlands.BruhatTits.IntegralModels.IntegralRootPerfectLifting
import Langlands.BruhatTits.IntegralModels.IntegralTorusRootSupport
import Langlands.Geometry.Building.IntegerAffineRootLocalFiniteness
import Langlands.Geometry.Building.IntegerBuildingFacetOrder
import Langlands.Geometry.Building.MaximalUnramifiedBuildingData
import Langlands.Geometry.Building.UnramifiedZeroTransport
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.Geometry.Building.DepthZero.ReductiveSpecialFibreRoots

/-! # Quotient roots annihilate displacements in an integral fixer -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.LocalGalois.Separable Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building.MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "R" => fixedFieldIntegers F

variable {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
variable [IsAffineHom H.X.hom] (B : BuildingData F H)

private local instance : IsDiscreteValuationRing R :=
  fixedFieldIntegersIsDVR_of_valuesFromBase F (fixedFieldValuesFromBase F)
private local instance : HenselianLocalRing R := fixedFieldIntegersIsHenselian F
private local instance : IsAlgClosed (IsLocalRing.ResidueField R) :=
  (fixedFieldResidueIsAlgClosure F).1

private local instance : MulAction (normalizerPoints B.i) B.Apartment :=
  inferInstanceAs (MulAction (normalizerPoints B.i) B.apartment.Apartment)

/-- Every reductive-quotient root of a model fixing two points is zero on
their displacement, under the character identification through a common
integral apartment torus. -/
def QuotientRootDisplacementStatement : Prop :=
  ∀ (D : RelativeComponentModelData R K H) (g : rationalPoints H) (a b : B.Apartment),
    D.neutral.integralPoints ≤ B.pointwiseFixer (B.translatedApartmentMap g '' {a, b}) →
    ∀ (T : IntegralTorusData D B.S (B.i ≫ (H.innerIso g).hom))
      (hT : T.IsClosedSplit) (Q : SpecialFibreQuotientData D), Q.IsReductiveQuotient →
      ∀ w : V B.S, (Submodule.Quotient.mk w : TranslationSpace B.i) = b -ᵥ a →
        ∀ χ ∈ relativeRoots (T.specialFibreInclusion ≫ Q.projection),
          eval B.S ((T.characterSpecialization hT.1).symm χ) w = 0

set_option maxHeartbeats 2500000 in
/-- A lift of a quotient root point outside the radical supplies an
integral opposite-factor reflection. Its hyperplane contains both points. -/
theorem quotientRootDisplacement : QuotientRootDisplacementStatement B := by
  intro D g a b hfix T hT Q hQ w hw χ hχ
  let : Smooth H.X.hom := B.isConnectedReductive.smooth
  let : Smooth D.neutral.group.X.hom := D.neutral_smooth
  obtain ⟨β, hβ, he⟩ := T.relativeRoots_quotient_subset_image hT.1 Q hQ hχ
  have hχβ : (T.characterSpecialization hT.1).symm χ = β := by rw [← he, AddEquiv.symm_apply_apply]
  have hβ₀ : β ∈ relativeRoots B.i := by
    simpa only [relativeRoots_eq_roots, roots_comp_iso_hom] using hβ
  let α : relativeRoots B.i := ⟨β, hβ₀⟩
  have hβq : T.characterSpecialization hT.1 β ∈
      relativeRoots (T.specialFibreInclusion ≫ Q.projection) := by
    rw [he]
    exact hχ
  obtain ⟨x, hxroot, _, hxout, hxoutgen⟩ :=
    T.exists_integral_root_point_outside_nsmul_of_perfectResidue hT.1 Q hQ hβq (n := 2) le_rfl
  let p := D.neutral.integralPointMap x
  let u := rationalPoints.map (H.innerIso g).inv p
  have hpu : rationalPoints.map (H.innerIso g).hom u = p := by
    simp only [u, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
      Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  have hu : u ∈ B.rootGroup α := by
    have h := RelativeRoot.comp_mem_subgroup (B.i ≫ (H.innerIso g).hom) β
      (H.innerIso g).inv hxroot
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
    exact h
  have hp1 : p ≠ 1 := by
    intro e
    apply hxoutgen
    change p ∈ rootGroupPoints (B.i ≫ (H.innerIso g).hom) (2 • β)
    rw [e]
    exact (rootGroupPoints _ _).one_mem
  have hu1 : u ≠ 1 := by
    intro e
    apply hp1
    rw [← hpu, e, map_one]
  have hpint : p ∈ D.neutral.integralPoints := ⟨x, rfl⟩
  have hpnon : p ∉ Q.positivePoints := by
    rintro ⟨y, hy, hyx⟩
    have ey : y = x := D.neutral.integralPointMap_injective hyx
    subst y
    have hqx : Q.reductiveReduction x = 1 := by
      rw [← MonoidHom.mem_ker, Q.ker_reductiveReduction hQ.2.1]
      exact hy
    apply hxout
    change Q.reductiveReduction x ∈ _
    rw [hqx]
    exact ((RelativeRoot.subgroup (T.specialFibreInclusion ≫ Q.projection)
      (2 • T.characterSpecialization hT.1 β)).carrier _).one_mem
  obtain ⟨q, hq⟩ := B.hasOppositeFactorPairs α α.property u hu hu1
  have hq' := hq.map (H.innerIso g).hom rfl
  have hqint := T.integral_oppositeFactors_of_not_mem_positivePoints hT.1 Q hQ
    B.isConnectedReductive (B.isMaximalSplitTorus.comp_iso (H.innerIso g)) hβ
    (hpu.symm ▸ hxroot) (hpu.symm ▸ hp1) (hpu.symm ▸ hpint) hq' (hpu.symm ▸ hpnon)
  let m := B.reflectionElement hq
  have hm : rationalPoints.map (H.innerIso g).hom (m : rationalPoints H) ∈
      D.neutral.integralPoints := by
    rw [show (m : rationalPoints H) = q.1 * u * q.2 from rfl, map_mul, map_mul]
    exact D.neutral.integralPoints.mul_mem
      (D.neutral.integralPoints.mul_mem hqint.1 (hpu.symm ▸ hpint)) hqint.2
  have hmfix (z : B.Apartment) (hz : z ∈ ({a, b} : Set B.Apartment)) : m • z = z := by
    have h := B.apartment.mem_pointwiseFixer.mp (hfix hm) _ ⟨z, hz, rfl⟩
    rw [rationalPoints_map_innerIso] at h
    change (g * (m : rationalPoints H) * g⁻¹) • (g • B.apartmentMap z) =
      g • B.apartmentMap z at h
    simp only [mul_smul, inv_smul_smul] at h
    apply B.apartmentMap_injective
    rw [← B.normalizer_smul_apartmentMap]
    exact MulAction.injective g h
  have hzero (z : B.Apartment) (hz : z ∈ ({a, b} : Set B.Apartment)) :
      B.reflectionFunctional α u z = 0 := by
    have heq := B.reflectionFunctional_reflectionElement_same_root (g₀ := u) hu hu1 hq z
    change B.reflectionFunctional α u (m • z) = _ at heq
    rw [hmfix z hz] at heq
    linarith
  have ha := hzero a (Set.mem_insert _ _)
  have hb := hzero b (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have heval := (B.reflectionFunctional α u).linear_apply_vsub b a
  rw [IntegerValuationBuildingData.reflectionFunctional_linear, hb, ha, vsub_self, ← hw,
    rootForm_mk] at heval
  simpa only [hχβ] using heval

end Langlands.Geometry.Building.MaximalUnramified
