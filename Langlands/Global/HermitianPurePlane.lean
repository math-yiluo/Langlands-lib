import Langlands.Global.HermitianExtendedLevi
import Langlands.Global.HermitianPlaneInclusion
import Langlands.Global.HermitianNullTopology

/-! # The hyperbolic plane as the complement of a frame axis -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.Shimura Module NumberField
open scoped TensorProduct Classical
namespace Langlands.Global.WeilSiegel

variable {ι D : Type} [Fintype ι] [IsEmpty ι] [Ring D]
local notation "V" => ((ι → D) × D × D)
local notation "W" => (D × D × D)
section Scalar
variable {R : Type} [CommRing R] [Algebra R D] (σ : AlgebraInvolution R D) (c : ι → D) (a : D)
local notation "U" => pairingIsometries R (extendedFramePair σ c)
local notation "G" => frameUnitary σ a

/-- Put the additional line before the two isotropic coordinates. -/
private def axisEquiv (R ι D : Type) [CommRing R] [IsEmpty ι] [Ring D] [Algebra R D] :
    (((ι → D) × D × D) × D) ≃ₗ[R] (D × D × D) where
  toFun x := (x.2,x.1.2)
  invFun y := ((0,y.2),y.1)
  left_inv _ := Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

local notation "E" => axisEquiv R ι D

private theorem axisEquiv_pair (x y : V × D) : framePair σ a (E x) (E y) =
    σ x.2 * a * y.2 + extendedFramePair σ c x.1 y.1 := by
  simp [framePair,axisEquiv,extendedFramePair,diagonalPair]

/-- Adjoin a fixed line to an isometry of a hyperbolic plane. -/
def purePlaneFrame : U →* G where
  toFun g := ⟨((E).symm.trans (g.val.prodCongr (LinearEquiv.refl R D))).trans E,by
    intro x y
    obtain ⟨x,rfl⟩ := (E).surjective x
    obtain ⟨y,rfl⟩ := (E).surjective y
    simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply]
    rw [axisEquiv_pair σ c a,axisEquiv_pair σ c a]
    exact congrArg (σ x.2 * a * y.2 + ·) (g.property x.1 y.1)⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    rfl
  map_mul' g h := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change E (g.val (h.val ((E).symm x).1),x.1) = E (g.val ((E).symm (E (h.val ((E).symm x).1,x.1))).1,x.1)
    rw [(E).symm_apply_apply]

local notation "j" => purePlaneFrame σ c a

theorem purePlaneFrame_apply (g : U) (x : W) :
    (j g).val x = (x.1,(g.val (0,x.2)).2) := rfl

theorem purePlaneFrame_fix (g : U) : (j g).val (1,0,0) = (1,0,0) := by
  rw [purePlaneFrame_apply]
  change ((1:D),(g.val 0).2) = _
  rw [map_zero]
  rfl

theorem purePlaneFrame_injective : Function.Injective j := by
  intro g h he
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  have H := congrArg (fun k : G => k.val (E (x,0))) he
  change E (g.val ((E).symm (E (x,0))).1,0) = E (h.val ((E).symm (E (x,0))).1,0) at H
  rw [(E).symm_apply_apply] at H
  exact congrArg Prod.fst ((E).injective H)

theorem exists_purePlaneFrame (ha : IsUnit a) (g : G) (hg : g.val (1,0,0) = (1,0,0)) :
    ∃ h, j h = g := by
  let T := ((E).trans g.val).trans (E).symm
  have hs (x : V × D) : (T x).2 = x.2 := by
    have h := g.property (1,0,0) (E x)
    rw [hg] at h
    apply ha.mul_left_cancel
    change a * (g.val (E x)).1 = a * (E x).1
    simpa [framePair] using h
  have hT (x y : V × D) : extendedFramePair σ c (T x).1 (T y).1 = extendedFramePair σ c x.1 y.1 := by
    have h : framePair σ a (E (T x)) (E (T y)) = framePair σ a (E x) (E y) := by
      simp only [T,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
      exact g.property _ _
    rw [axisEquiv_pair σ c a,axisEquiv_pair σ c a,hs,hs] at h
    exact add_left_cancel h
  obtain ⟨k,hk⟩ := exists_pairingIsometry_prod R (extendedFramePair σ c)
    (extendedFramePair_separates σ c isEmptyElim) T hs hT
  refine ⟨k,Subtype.ext (LinearEquiv.ext fun x => ?_)⟩
  change E (k.val ((E).symm x).1,((E).symm x).2) = g.val x
  rw [← hk]
  simp only [T,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]

variable [TopologicalSpace R] [IsTopologicalRing R] [Module.Free R D] [Module.Finite R D]

theorem continuous_purePlaneFrame : Continuous j := by
  let : TopologicalSpace D := moduleTopology R D
  let : IsModuleTopology R D := ⟨rfl⟩
  let : ContinuousAdd D := IsModuleTopology.toContinuousAdd R D
  have h (x : W) : Continuous fun g : U => (j g).val x :=
    continuous_const.prodMk (continuous_pairingIsometry_eval R (extendedFramePair σ c) (0,x.2)).snd
  apply continuous_frameUnitary_of_eval σ a j h
  intro x
  have hh : Continuous fun g : U => (j g⁻¹).val x := (h x).comp continuous_inv
  simp only [map_inv] at hh
  exact hh
end Scalar

variable [Algebra ℚ D] (θ : AlgebraInvolution ℚ D) (c : ι → D) (a : rationalLevels θ)
  [Module.Finite ℚ D] (S : Type) [CommRing S] [Algebra ℚ S]
local notation "p" => (fun i => (1:S) ⊗ₜ[ℚ] c i)
local notation "b" => ((1:S) ⊗ₜ[ℚ] (a:D))

/-- Extending scalars commutes with adjoining the fixed line. -/
theorem purePlaneFrame_extend (g : pairingIsometries ℚ (extendedFramePair θ c)) :
    purePlaneFrame (θ.baseChange S) p b (extendPlaneIsometry θ c S g) =
      extendFrameUnitary θ a S (purePlaneFrame θ c (a:D) g) := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply (extendedFrameBasis (finBasis ℚ W) S).ext
  intro i
  rw [extendedFrameBasis_apply]
  let x := finBasis ℚ W i
  change (purePlaneFrame (θ.baseChange S) p b (extendPlaneIsometry θ c S g)).val
    (frameExtension S x) = (extendFrameUnitary θ a S (purePlaneFrame θ c (a:D) g)).val
    (frameExtension S x)
  rw [extendFrameUnitary_extension,purePlaneFrame_apply,purePlaneFrame_apply]
  have h : ((0 : ι → S ⊗[ℚ] D),(frameExtension S x).2) =
      extendedFrameTensor (k := ℚ) (1:S) ((0 : ι → D),x.2) := Prod.ext (Subsingleton.elim _ _) rfl
  rw [h,extendPlaneIsometry_tmul]
  rfl

end Langlands.Global.WeilSiegel
