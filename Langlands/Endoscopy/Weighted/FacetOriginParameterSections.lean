import Langlands.Endoscopy.Weighted.FacetOriginParameterCriterion
import Langlands.GroupScheme.Torus.FixedSubgroupSmoothAlgebraBridge
import Langlands.GroupScheme.IntegralModel.AffineWeilPoints

/-! # Section coordinates for translated shifted reduction fibres -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 50000

namespace Langlands.Endoscopy.Weighted.Facet.OriginFibre

open Langlands.GroupScheme LocalGalois.Separable Ngo Nonstandard
open scoped GeometricLie RationalLie

section Sections

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] {G : GroupScheme (Spec (CommRingCat.of K))}
    (M : IntegralModel R K G)

/-- The same affine presentation serves for sections and dual number points. -/
def sectionCoordinates :
    M.integralSections ≃ (Lie.coordinateAlgebra M.group →ₐ[R] R) :=
  (AffineWeil.sectionsCoeffEquiv R M.group).toEquiv.trans (Lie.pointCoordinates M.group)

theorem reduction_eq_iff [IsLocalRing R] (s t : M.integralSections) :
    M.reduction s = M.reduction t ↔
      ∀ a, sectionCoordinates M s a - sectionCoordinates M t a ∈ maximalIdeal R := by
  let ρ := Algebra.ofId R (ResidueField R)
  let f (x : M.integralSections) :=
    Lie.affineMap M.group ρ (AffineWeil.sectionsCoeffEquiv R M.group x)
  have hf (x : M.integralSections) :
      (f x).left = IntegralModel.residueBaseMap R ≫ x.left := by
    unfold f
    rw [Lie.affineMap_apply, Over.comp_left, AffineWeil.sectionsCoeffEquiv_left]
    rfl
  have h : M.reduction s = M.reduction t ↔ f s = f t := by
    constructor
    · intro he
      apply Over.OverMorphism.ext
      rw [hf, hf, ← baseChangeSectionHom_fst _ M.group s, ← baseChangeSectionHom_fst _ M.group t]
      unfold IntegralModel.reduction at he
      rw [he]
    · intro he
      have hst := congrArg (fun y : Lie.AffinePoints M.group (ResidueField R) => y.left) he
      rw [hf, hf] at hst
      apply Over.OverMorphism.ext
      rw [IntegralModel.reduction_left, IntegralModel.reduction_left]
      apply Limits.pullback.hom_ext
      · rw [Limits.pullback.lift_fst, Limits.pullback.lift_fst, hst]
      · rw [Limits.pullback.lift_snd, Limits.pullback.lift_snd]
  rw [h, ← (Lie.pointCoordinates M.group (A := ResidueField R)).injective.eq_iff]
  unfold f
  rw [Lie.pointCoordinates_naturality, Lie.pointCoordinates_naturality]
  constructor
  · intro he a
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact AlgHom.congr_fun he a
  · intro he
    apply AlgHom.ext
    intro a
    have ha := he a
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero] at ha
    exact ha

end Sections

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {S : SplitChart R k} (M : C.OriginModel S)

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F

variable (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F))
    (a : GeometricLie.Points (SeparableClosure F) C.G)

/-- Undo the shift on the generic point of an integral section, then
translate on the left by the specified geometric point. -/
def parameterPoint (y : Lie.coordinateAlgebra M.model.group →ₐ[O] O) :
    GeometricLie.Points K C.G :=
  a * ((C.point h)⁻¹ * (sectionsEquiv C.G).symm
    (M.model.integralPointMap ((sectionCoordinates M.model).symm y)) * C.point h)

theorem image_parameterPoint (s : M.model.integralSections) :
    parameterPoint M h a '' {y : Lie.coordinateAlgebra M.model.group →ₐ[O] O |
      ∀ b, y b - sectionCoordinates M.model s b ∈ maximalIdeal O} =
      (fun p => a * p) '' fibre M h (M.reduce s) := by
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    let t := (sectionCoordinates M.model).symm y
    have ht : M.model.reduction t = M.model.reduction s := by
      rw [reduction_eq_iff, show sectionCoordinates M.model t = y from
        (sectionCoordinates M.model).apply_symm_apply y]
      exact hy
    refine ⟨(C.point h)⁻¹ * (sectionsEquiv C.G).symm (M.model.integralPointMap t) *
      C.point h, ⟨t, congrArg M.special ht, ?_⟩, rfl⟩
    rw [← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right, MulEquiv.apply_symm_apply]
  · rintro ⟨p, ⟨t, ht, hp⟩, rfl⟩
    have ht' : M.model.reduction t = M.model.reduction s := M.special.injective ht
    refine ⟨sectionCoordinates M.model t, (reduction_eq_iff M.model t s).mp ht', ?_⟩
    unfold parameterPoint
    rw [Equiv.symm_apply_apply, hp, MulEquiv.symm_apply_apply]
    exact congrArg (a * ·) (by group)

/-- Tangent detection on the integral model implies the parameter conclusion
on all its translated residue fibres. -/
theorem translated_of_detection
    (hselect : CommutativeAlgebra.HenselianParametersStatement.{u})
    (hdet : ∀ (x : Lie.coordinateAlgebra M.model.group →ₐ[O] O)
      (t : Lie.coordinateAlgebra M.model.group →ₐ[O] DualNumber O),
      (∀ b, (t b).fst = x b) →
      (∀ b, HasTameRealization B (parameterPoint M h a) b → (t b).snd ∈ maximalIdeal O) →
      ∀ b, (t b).snd ∈ maximalIdeal O)
    (z : GeometricLie.Points (AlgebraicClosure k) S.G) :
    Nonempty (TameParameters B ((fun p => a * p) '' fibre M h z)) := by
  have : Smooth M.model.group.X.hom := M.smooth
  have : Algebra.Smooth O (Lie.coordinateAlgebra M.model.group) :=
    Diagonalizable.FixedSubgroupSmoothAlgebraBridge.coordinateAlgebra_smooth M.model.group
  obtain ⟨s, rfl⟩ := M.reduce_surjective z
  rw [← image_parameterPoint]
  exact of_regular_coordinates B (parameterPoint M h a) hselect _ (hdet _)

end Langlands.Endoscopy.Weighted.Facet.OriginFibre
