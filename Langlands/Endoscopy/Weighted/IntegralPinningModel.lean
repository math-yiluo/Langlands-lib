import Langlands.Endoscopy.Weighted.IntegralPairing
import Langlands.Endoscopy.Weighted.GeometricFixedCosetProof
import Langlands.Endoscopy.Weighted.UnramifiedUnitLangProof

/-! # Testing the torus coordinates in a closed ambient model -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme LocalGalois LocalGalois.Separable ValuativeRel
open UnramifiedUnitLangProof

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {U J : Type*} [CommGroup U] [Group J]
  [MulDistribMulAction (Gal(SeparableClosure F/F)) J]
  {act : Gal(SeparableClosure F/F) →* MulAut U}

local notation "Ω" => SeparableClosure F
local notation "Γ" => Gal(SeparableClosure F/F)

/-- The simply connected torus is cut out by a closed inclusion of
models. The group of geometric points is written in the coordinates `J`. -/
structure IntegralPinningModel (M : IntegralPointModel F act) (sc : U →* J) where
  G : GroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffine G.X.left]
  [finite : LocallyOfFiniteType G.X.hom]
  [torus : IsAffine M.group.toGrp.X.left]
  N : IntegralModel ↥𝒪[F] F G
  j : M.group.toGrp ⟶ G
  inclusion : M.model.Hom N j
  closed : IsClosedSubgroup inclusion.hom
  coord : G.affinePoints (CommAlgCat.of F Ω) ≃* J
  equivariant : ∀ (σ : Γ) x, coord (σ • x) = σ • coord x
  restrict : ∀ x, coord (GroupScheme.affinePointsTarget M.group.toGrp j (CommAlgCat.of F Ω) x) = sc (M.coord x)

namespace IntegralPinningModel
variable {M : IntegralPointModel F act} {sc : U →* J} (A : IntegralPinningModel M sc)

/-- The ambient subgroup over the integers of the maximal unramified extension. -/
def units : Subgroup J := (unramifiedUnit A.N).map A.coord.toMonoidHom

theorem smul_mem (σ : Γ) {x : J} (hx : x ∈ A.units) : σ • x ∈ A.units := by
  let := A.affine
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨σ • y, smul_mem_unramifiedUnit A.N σ hy, A.equivariant σ y⟩

theorem inertia {x : J} (hx : x ∈ A.units) (σ : Γ) (hσ : σ ∈ separableInertia F) :
    σ • x = x := by
  let := A.affine
  obtain ⟨y, hy, rfl⟩ := hx
  have hd := ((UnramifiedUnitLangProof.mem_unramifiedUnit_iff A.N y).mp hy).2
  have he : σ • y = (1 : Γ) • y := smul_eq_smul_of_definedOver hd fun u hu =>
    (mem_inertiaFixedField_iff F _).mp hu σ hσ
  rw [one_smul] at he
  exact (A.equivariant σ y).symm.trans (congrArg A.coord he)

theorem lc {x : J} (hx : x ∈ A.units) : IsLocallyConstant (fun σ : Γ => σ • x) := by
  let := A.affine
  let := A.finite
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨E, hE, _, _, hd⟩ := exists_finite_definedOver A.N hy
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => ?_
  have ho := E.fixingSubgroup_isOpen.preimage
    (show Continuous (fun τ : Γ => σ⁻¹ * τ) from continuous_const.mul continuous_id)
  have hσ : σ ∈ (fun τ : Γ => σ⁻¹ * τ) ⁻¹' (E.fixingSubgroup : Set Γ) := by simp
  filter_upwards [ho.mem_nhds hσ] with τ ht
  change τ • A.coord y = σ • A.coord y
  rw [← A.equivariant, ← A.equivariant]
  exact congrArg A.coord (smul_eq_smul_of_definedOver hd fun u hu =>
    σ.symm_apply_eq.mp ((IntermediateField.mem_fixingSubgroup_iff _ _).mp ht u hu))

theorem mem_iff (a : U) : sc a ∈ A.units ↔ a ∈ Set.range M.inclusion := by
  let := A.torus
  have hr : a ∈ Set.range M.inclusion ↔ M.coord.symm a ∈ unramifiedUnit M.model := by
    rw [M.mem_range_iff, UnramifiedUnitLangProof.mem_unramifiedUnit_iff]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h z
      apply (mem_inertiaFixedField_iff F _).mpr
      intro σ hσ
      have he : GaloisPoint.conjugate F Ω M.group.toGrp σ (M.coord.symm a) =
          M.coord.symm a := by
        apply M.coord.injective
        rw [M.equivariant, M.coord.apply_symm_apply, h σ hσ]
      rw [← GaloisPoint.coordinates_conjugate, he]
    · intro h σ hσ
      have he : σ • M.coord.symm a = (1 : Γ) • M.coord.symm a :=
        smul_eq_smul_of_definedOver h fun u hu => (mem_inertiaFixedField_iff F _).mp hu σ hσ
      rw [one_smul] at he
      have hc := M.equivariant σ (M.coord.symm a)
      change M.coord (σ • M.coord.symm a) = _ at hc
      rw [he, M.coord.apply_symm_apply] at hc
      exact hc.symm
  rw [hr]
  rw [unramifiedUnit_eq_comap A.N M.model A.inclusion A.closed, Subgroup.mem_comap]
  refine ⟨fun ha => ?_, fun ha => ⟨_, ha, (A.restrict _).trans (congrArg sc
    (M.coord.apply_symm_apply a))⟩⟩
  obtain ⟨x, hx, he⟩ := ha
  have h : GroupScheme.affinePointsTarget M.group.toGrp A.j (CommAlgCat.of F Ω) (M.coord.symm a) = x := by
    apply A.coord.injective
    rw [A.restrict, M.coord.apply_symm_apply]
    exact he.symm
  rwa [h]

theorem integral (a : U) (ha : sc a ∈ A.units) :
    M.model.HasIntegralCoordinates Ω (M.coord.symm a) :=
  ((M.mem_range_iff a).mp ((A.mem_iff a).mp ha)).1

end IntegralPinningModel
end Langlands.Endoscopy.Weighted
