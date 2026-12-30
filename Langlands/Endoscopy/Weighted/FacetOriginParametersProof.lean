import Langlands.Endoscopy.Weighted.FacetOriginParameterAdjoint
import Langlands.Endoscopy.Weighted.FacetOriginParameterCharacters
import Langlands.Endoscopy.Weighted.FacetOriginTangentDetection
import Langlands.CommutativeAlgebra.HenselianParametersProof
import Langlands.CommutativeAlgebra.SeparableSectionDivisibilityProof

/-! # Tame parameters on shifted reduction fibres -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.Facet.OriginFibre

open Langlands.GroupScheme LocalGalois.Separable Ngo Nonstandard
open scoped GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {S : SplitChart R k} {t : Transport R k}
  {v : ToralPoint D ℚ} {N : ℕ}

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G
local notation "bc" => Lie.kernelBaseChangeLinearEquiv F K C.G K

open ParameterLevel

private theorem tangent_divisible
    (hdiv : CommutativeAlgebra.SeparableSectionDivisibilityStatement.{u})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.Realizes t) (hv : t.Position v) (M : C.OriginModel S)
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K} (hh : C.Shift v h)
    (a : GeometricLie.Points K C.G) (ha : ∀ σ ∈ B.tameField.fixingSubgroup, σ • a = a)
    (hi : ∀ σ : Gal(K/F), sectionsEquiv C.G (move C h a (σ • a)) ∈ M.model.integralPoints)
    (s : M.model.integralSections) (W : M.model.LieModule)
    (hsmall : SmallOnTame B M.model (source C h a) s W) :
    ∃ d : O, d ∈ maximalIdeal O ∧ ∃ Z : M.model.LieModule, W = d • Z := by
  have hχ (χ : rationalCharacters (extG C.G)) : B.ReducesTo
      (MatrixRepresentation.characterTangentScalar χ ((bc).symm (image M W)).toMul) 0 := by
    rw [image, LinearEquiv.symm_apply_apply]
    exact character_small M s W hdiv hC hv hh ha hi hsmall χ
  obtain ⟨d,hd,Z,hZ,he⟩ := detects_tangent hp hr (image M W) (image_bound M W)
    (adjoint_small M s W hdiv hC hv hh ha hi hsmall) hχ
  obtain ⟨U, hU⟩ := (M.lattice Z).mpr hZ
  refine ⟨d,hd,U,M.model.lieMap_injective ?_⟩
  rw [map_smul, hU, GenericLie.smul_def]
  apply (GenericLie.equiv O (extG C.G)).injective
  apply (bc).injective
  rw [map_smul, map_smul]
  change image M W = (d : K) • bc ((bc).symm Z)
  rwa [LinearEquiv.apply_symm_apply]

/-- Tame functions detect integral tangents at every section of the origin model. -/
theorem parameter_detection
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.Realizes t) (hv : t.Position v) (M : C.OriginModel S)
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K} (hh : C.Shift v h)
    (a : GeometricLie.Points K C.G) (ha : ∀ σ ∈ B.tameField.fixingSubgroup, σ • a = a)
    (hi : ∀ σ : Gal(K/F), sectionsEquiv C.G (C.point h * (a⁻¹ * (σ • a)) * (C.point h)⁻¹) ∈
      M.model.integralPoints) (x : Lie.coordinateAlgebra M.model.group →ₐ[O] O)
    (u : Lie.coordinateAlgebra M.model.group →ₐ[O] DualNumber O) (hu : ∀ b, (u b).fst = x b)
    (hs : ∀ b, HasTameRealization B (parameterPoint M h a) b → (u b).snd ∈ maximalIdeal O) :
    ∀ b, (u b).snd ∈ maximalIdeal O := by
  obtain ⟨s, rfl⟩ := (sectionCoordinates M.model).surjective x
  obtain ⟨W, rfl⟩ := translated_tangent M.model s u hu
  obtain ⟨d,hd,Z,rfl⟩ := tangent_divisible CommutativeAlgebra.separableSectionDivisibility
    hp hr hC hv M hh a ha hi s W hs
  exact small_translated_tangent M.model s Z d hd

/-- Stability of a left translate suffices when the translator is tame. -/
theorem tameParameters_left
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.Realizes t) (hv : t.Position v) (M : C.OriginModel S)
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K} (hh : C.Shift v h)
    (a : GeometricLie.Points K C.G) (ha : ∀ σ ∈ B.tameField.fixingSubgroup, σ • a = a)
    (z : GeometricLie.Points (AlgebraicClosure k) S.G)
    (hst : ∀ σ : Gal(K/F), ∀ x ∈ (fun b => a * b) '' fibre M h z,
      σ • x ∈ (fun b => a * b) '' fibre M h z) :
    Nonempty (TameParameters B ((fun b => a * b) '' fibre M h z)) :=
  translated_of_detection M h a CommutativeAlgebra.henselianParameters
    (parameter_detection hp hr hC hv M hh a ha (displacement hC hv M hh z hst)) z

/-- For a fibre without a left translation no stability hypothesis is needed. -/
theorem tameParameters
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.Realizes t) (hv : t.Position v) (M : C.OriginModel S)
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K} (hh : C.Shift v h)
    (z : GeometricLie.Points (AlgebraicClosure k) S.G) :
    Nonempty (TameParameters B (fibre M h z)) := by
  have hd := parameter_detection hp hr hC hv M hh 1
    (fun σ _ => smul_one σ) (fun σ => by simp)
  simpa only [one_mul, Set.image_id'] using
    translated_of_detection M h 1 CommutativeAlgebra.henselianParameters hd z

theorem tameParametersStatement : TameParametersStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N hp hr _ hC hv S _ M h hh z _ _
  exact tameParameters hp hr hC hv M hh z

end Langlands.Endoscopy.Weighted.Facet.OriginFibre
