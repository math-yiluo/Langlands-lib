import Langlands.Endoscopy.Weighted.IntegralGalois
import Langlands.GroupScheme.LocalUnramifiedTwistDescent

/-! # Unramified integral points in the geometric generic fibre -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Unramified
open _root_.AlgebraicGeometry Langlands.GroupScheme Langlands.LocalGalois.Separable
open ValuativeRel Lie
open scoped CategoryTheory.MonObj

universe u
variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]

local notation "Ω" => SeparableClosure K
local notation "𝔄" => (fixedFieldIntegers K)
local instance : Algebra 𝒪[K] 𝔄 := Valuation.HasExtension.instAlgebraInteger
  (vR := ValuativeRel.valuation K) (vA := fixedFieldValuation K)

/-- Canonical embedding of the unramified integers into the separable closure. -/
def geometricInclusion : 𝔄 →ₐ[𝒪[K]] Ω where
  toFun x := x.val.val
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem geometricInclusion_injective : Function.Injective (geometricInclusion K) :=
  fun _ _ => integerAction_ext K

theorem mem_geometricInclusion_iff (x : Ω) : x ∈ (geometricInclusion K).range ↔
    IsIntegral 𝒪[K] x ∧ ∀ i ∈ separableInertia K, i x = x := by
  let j := (fixedFieldToSepClosure K).restrictScalars 𝒪[K]
  rw [← mem_inertiaFixedField_iff]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨?_, a.val.property⟩
    exact ((IntegralModel.mem_range_fixedFieldIntegers_iff_isIntegral a.val).mp
      ⟨a, rfl⟩).map j
  · rintro ⟨hi, hx⟩
    let y : inertiaFixedField K := ⟨x, hx⟩
    have hy : IsIntegral 𝒪[K] y := (isIntegral_algHom_iff j j.injective).mp hi
    obtain ⟨a, ha⟩ := (IntegralModel.mem_range_fixedFieldIntegers_iff_isIntegral y).mpr hy
    exact ⟨a, congrArg j ha⟩

variable {G : GroupScheme (Spec (CommRingCat.of K))} (M : IntegralModel 𝒪[K] K G)

/-- Map integral points over the maximal unramified extension to geometric
points of the specified generic group, using the model's generic isomorphism. -/
def geometricPoints : AffinePoints M.group 𝔄 →* G.affinePoints (CommAlgCat.of K Ω) :=
  (M.modelPointEquiv Ω).symm.toMonoidHom.comp (affineMap M.group (geometricInclusion K))

theorem geometricPoints_model (a : AffinePoints M.group 𝔄) :
    M.modelPointEquiv Ω (geometricPoints K M a) = affineMap M.group (geometricInclusion K) a :=
  (M.modelPointEquiv Ω).apply_symm_apply _

theorem geometricPoints_injective [IsAffineHom M.group.X.hom] :
    Function.Injective (geometricPoints K M) :=
  (M.modelPointEquiv Ω).symm.injective.comp
    (injective_affine M.group (geometricInclusion K) (geometricInclusion_injective K))

theorem geometricPoints_equivariant (σ : Gal(Ω/K)) (a : AffinePoints M.group 𝔄) :
    geometricPoints K M (pointAction K M.group σ a) =
      GaloisPoint.conjugate K Ω G σ (geometricPoints K M a) := by
  apply (M.modelPointEquiv Ω).injective
  rw [GaloisPoint.conjugate, M.modelPointEquiv_affinePointMap, geometricPoints_model,
    geometricPoints_model]
  have h : (geometricInclusion K).comp (integerAction K σ) =
      (σ.toAlgHom.restrictScalars 𝒪[K]).comp (geometricInclusion K) :=
    AlgHom.ext (integerAction_coe K σ)
  change affineMap M.group (geometricInclusion K) (affineMap M.group (integerAction K σ) a) = _
  rw [← affineMap_comp, h, affineMap_comp]
  rfl

set_option maxHeartbeats 800000 in
/-- In the geometric generic fibre, unramified integral points are precisely
integral points fixed by inertia. -/
theorem mem_geometricPoints_iff [IsAffineHom M.group.X.hom]
    (p : G.affinePoints (CommAlgCat.of K Ω)) : p ∈ Set.range (geometricPoints K M) ↔
    M.HasIntegralCoordinates Ω p ∧
      ∀ i ∈ separableInertia K, GaloisPoint.conjugate K Ω G i p = p := by
  let T := (geometricInclusion K).range
  let e := AlgEquiv.ofInjective (geometricInclusion K) (geometricInclusion_injective K)
  have : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  constructor
  · rintro ⟨x, rfl⟩
    constructor
    · have he : T.val.comp e.toAlgHom = geometricInclusion K := rfl
      have hx : affineMap M.group T.val (affineMap M.group e.toAlgHom x) =
          M.modelPointEquiv Ω (geometricPoints K M x) := by
        rw [← affineMap_comp, he, geometricPoints_model]
      intro a
      exact ((mem_geometricInclusion_iff K _).mp (M.mem_of_affinePointMap_eq Ω T _ _ hx a)).1
    · intro i hi
      rw [← geometricPoints_equivariant]
      change geometricPoints K M (affineMap M.group (integerAction K i) x) = _
      rw [integerAction_inert K hi, affineMap_id]
  · rintro ⟨hp, hi⟩
    have ht (a : Langlands.AlgebraicGeometry.PointTopology.AffineCoordinateRing 𝒪[K] M.group.X) :
        G.affinePointEvaluation (CommAlgCat.of K Ω) p (M.genericCoordinate a) ∈ T := by
      refine (mem_geometricInclusion_iff K _).mpr ⟨hp a, ?_⟩
      intro i h
      have he := congrArg (fun q => G.affinePointEvaluation (CommAlgCat.of K Ω) q
        (M.genericCoordinate a)) (hi i h)
      exact (G.affinePointEvaluation_map (CommAlgCat.ofHom i.toAlgHom) p
        (M.genericCoordinate a)).symm.trans he
    obtain ⟨x, hx⟩ := M.exists_affinePointMap_eq_of_mem Ω T p ht
    have he : (geometricInclusion K).comp e.symm.toAlgHom = T.val :=
      AlgHom.ext fun y => congrArg Subtype.val (e.apply_symm_apply y)
    refine ⟨affineMap M.group e.symm.toAlgHom x, (M.modelPointEquiv Ω).injective ?_⟩
    rw [geometricPoints_model, ← affineMap_comp, he]
    exact hx

end Langlands.Endoscopy.Weighted.Unramified
