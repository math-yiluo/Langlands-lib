import Langlands.Endoscopy.Weighted.FacetMotionKernel
import Langlands.Endoscopy.Weighted.FacetMotionLift
import Langlands.Endoscopy.Weighted.FacetMotionParameters
import Langlands.Endoscopy.Weighted.FacetMotionSmooth
import Langlands.Endoscopy.Weighted.FacetOriginParameterSections

/-! # Tame parameters on a constrained motion fibre -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart.OriginModel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois LocalGalois.Separable OriginFibre FiniteTransporter
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {S : SplitChart R k} (M : C.OriginModel S)
    {v w : ToralPoint D ℚ} {t : Transport R k}
    {a b : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F)}
    {z : GeometricLie.Points (AlgebraicClosure k) S.G}
    {x : GeometricLie.Points (SeparableClosure F) C.G}
    {L : (D.X →ₗ[ℤ] ℤ) → (D.X →ₗ[ℤ] ℤ) → Prop}

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F
local notation "Ω" => AlgebraicClosure k

/-- Testing a relation on all cocharacters at all geometric parameters gives
a smooth closed condition on integral sections. -/
theorem smooth_transporter (L : (D.X →ₗ[ℤ] ℤ) → (D.X →ₗ[ℤ] ℤ) → Prop) :
    SmoothCondition M.model (fun r => ∀ l l', L l l' → C.TransportsPair (M.genericSection r) l l') := by
  classical
  obtain ⟨T⟩ := OriginMatrices.nonempty C S
  obtain ⟨J, l, l', n, u, hl, hn, hu, htest⟩ := T.exists_motionTests L
  let s := Units.map (sepClosureIntegers F).subtype.toMonoidHom u
  let s' := Units.map B.integerResidue.toMonoidHom u
  have hsec (p : D.X →ₗ[ℤ] ℤ) : ∃ r : M.model.integralSections,
      M.genericSection r = C.point (C.directionPoint p s) ∧
      M.reduce r = S.point (S.directionPoint p s') := M.reducesPoint_direction p u
  choose a ha _ using fun i : J => hsec (l i)
  choose b hb _ using fun i : J => hsec (l' i)
  have hc (i j : J) : Commute (a i, b i) (a j, b j) :=
    Prod.ext (M.commute_sections (ha i) (ha j)).eq (M.commute_sections (hb i) (hb j)).eq
  have hp (i : J) : (a i, b i) ^ n = 1 :=
    Prod.ext (M.section_pow (ha i) hu) (M.section_pow (hb i) hu)
  obtain ⟨I, hI, hfix⟩ := smooth_commuting M.model M.smooth hn a b hc hp
  refine ⟨I, hI, fun r => ?_⟩
  rw [← hfix]
  constructor
  · intro hr i
    apply M.genericSection_injective
    rw [map_mul, map_mul, ha, hb]
    exact mul_inv_eq_iff_eq_mul.mp (hr _ _ (hl i) s)
  · intro hr
    apply htest
    intro i
    have he := congrArg M.genericSection (hr i)
    rw [map_mul, map_mul, ha, hb] at he
    exact he

private theorem parameterPoint_eq (y : Lie.coordinateAlgebra M.model.group →ₐ[O] O) :
    parameterPoint M a (C.point a * (C.point b)⁻¹) y =
      (C.point b)⁻¹ * M.genericSection ((sectionCoordinates M.model).symm y) * C.point a := by
  have hc : Commute (C.point a) (C.point b) := by
    unfold Commute SemiconjBy
    rw [Chart.point_eq, Chart.point_eq, ← map_mul, ← map_mul, ← MonObj.mul_comp,
      ← MonObj.mul_comp, mul_comm a b]
  rw [hc.inv_right.eq]
  change (C.point b)⁻¹ * C.point a * ((C.point a)⁻¹ * M.genericSection _ * C.point a) = _
  group

/-- The coset of the direction kernel is the image of one residue class
of the integral transporter under the translated chart map. -/
theorem image_parameterPoint_transporter (hL : t.DirectionRelation L)
    (hx : M.ShiftedFibre a b z x) (hl : ∀ l l', L l l' → C.TransportsPair x l l')
    (s : M.model.integralSections) (hs : M.reduce s = z) :
    parameterPoint M a (C.point a * (C.point b)⁻¹) ''
      {y | (∀ l l', L l l' → C.TransportsPair
          (M.genericSection ((sectionCoordinates M.model).symm y)) l l') ∧
        ∀ c, y c - sectionCoordinates M.model s c ∈ IsLocalRing.maximalIdeal O} =
      {y | x⁻¹ * y ∈ M.directionKernel t a} := by
  ext p
  rw [Set.mem_ofPred_eq, ← M.same_motion_iff hL hx hl]
  constructor
  · rintro ⟨y, ⟨hy, hr⟩, rfl⟩
    rw [M.parameterPoint_eq]
    refine ⟨⟨(sectionCoordinates M.model).symm y, ?_, ?_⟩,
      fun i j hij => (hy i j hij).untranslate a b⟩
    · change M.genericSection _ = _
      group
    · have he : M.model.reduction ((sectionCoordinates M.model).symm y) =
          M.model.reduction s := by
        rw [reduction_eq_iff, Equiv.apply_symm_apply]
        exact hr
      exact (congrArg M.special he).trans hs
  · rintro ⟨⟨r, er, hr⟩, hp⟩
    change M.genericSection r = _ at er
    refine ⟨sectionCoordinates M.model r, ⟨?_, ?_⟩, ?_⟩
    · rw [Equiv.symm_apply_apply, er]
      exact fun i j hij => (hp i j hij).translate a b
    · exact (reduction_eq_iff M.model r s).mp (M.special.injective (hr.trans hs.symm))
    · rw [M.parameterPoint_eq, Equiv.symm_apply_apply, er]
      group

/-- Apply the tangent criterion on the smooth transporter. -/
theorem direction_parameters_of_detection
    (hselect : CommutativeAlgebra.HenselianParametersStatement.{u})
    (hdet : ∀ y, TameTangentTest B (parameterPoint M a (C.point a * (C.point b)⁻¹)) y)
    (hL : t.DirectionRelation L) (hx : M.ShiftedFibre a b z x)
    (hl : ∀ l l', L l l' → C.TransportsPair x l l') :
    Nonempty (TameParameters B {y | x⁻¹ * y ∈ M.directionKernel t a}) := by
  obtain ⟨s, es, hs⟩ := hx
  rw [← M.image_parameterPoint_transporter hL ⟨s, es, hs⟩ hl s hs]
  apply (hdet (sectionCoordinates M.model s)).of_smooth_condition hselect
  · rw [Equiv.symm_apply_apply]
    change M.genericSection s = _ at es
    rw [es]
    exact fun i j hij => (hl i j hij).translate a b
  · obtain ⟨I, hI, he⟩ := M.smooth_transporter L
    refine ⟨I, hI, fun y => ?_⟩
    have h := he ((sectionCoordinates M.model).symm y)
    change _ ↔ I ≤ RingHom.ker
      (sectionCoordinates M.model ((sectionCoordinates M.model).symm y)).toRingHom at h
    rwa [Equiv.apply_symm_apply] at h

end Langlands.Endoscopy.Weighted.Facet.Chart.OriginModel
