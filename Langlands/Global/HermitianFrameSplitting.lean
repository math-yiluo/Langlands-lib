import Langlands.Global.HermitianUnitaryExtension
import Langlands.Global.HermitianRationalOrbits
import Langlands.Global.HermitianBinaryPair

/-! # Splitting off the line of a nonisotropic frame -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open Langlands.Shimura Module
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

section General
variable {R D : Type} [CommRing R] [Ring D] [Algebra R D] (σ : AlgebraInvolution R D) (a t : D)
local notation "V" => (D × D × D)

/-- Coordinates with first vector `m` and the last two vectors perpendicular to it. -/
structure IsFrameSplitting (m : V) (e : V ≃ₗ[R] V) : Prop where
  first : e (1,0,0) = m
  right : ∀ (x : V) (d : D), e (frameRight d x) = frameRight d (e x)
  pair : ∀ x, framePair σ a m (e x) = t * x.1

/-- Restriction of the Hermitian pairing to the last two coordinates. -/
def framePlanePair (e : V ≃ₗ[R] V) (x y : D × D) := framePair σ a (e (0,x)) (e (0,y))

namespace IsFrameSplitting
variable {σ a t} {m : (D × D × D)} {e : (D × D × D) ≃ₗ[R] (D × D × D)} (h : IsFrameSplitting σ a t m e)
include h

theorem decompose (x : V) : e x = frameRight x.1 m + e (0,x.2) := by
  rw [← h.first, ← h.right, ← map_add]
  congr 1; ext <;> simp [frameRight]

theorem pairing (ha : σ a = a) (x y : V) :
    framePair σ a (e x) (e y) = σ x.1 * (t * y.1) + framePlanePair σ a e x.2 y.2 := by
  rw [h.decompose x,framePair_add_left,framePair_right_left,h.pair]
  have hz : framePair σ a (e (0,x.2)) m = 0 := by
    rw [← framePair_swap σ a ha, h.pair, mul_zero, σ.apply_zero]
  rw [h.decompose y,framePair_add_right,framePair_right_right,hz,zero_mul,zero_add]
  rfl

theorem plane_right (x : D × D) (d : D) :
    e (0,columnRight x d) = frameRight d (e (0,x)) := by
  rw [← h.right]; simp [frameRight,columnRight]

end IsFrameSplitting

end General

variable {B : Type} [Ring B] [Algebra ℚ B] (σ : AlgebraInvolution ℚ B) (a i : rationalLevels σ)
local notation "V" => (B × B × B)

theorem IsFrameSplitting.hermitian {m : V} {e : V ≃ₗ[ℚ] V}
    (h : IsFrameSplitting σ (a : B) i m e) (ha : IsUnit (a : B)) :
    IsHermitianColumnPair σ (framePlanePair σ a e) := by
  have hs : σ a = a := sub_eq_zero.mp a.property
  constructor
  · intro x y z
    have he : e (0,y+z) = e (0,y) + e (0,z) := by rw [← map_add]; simp
    rw [framePlanePair,he,framePair_add_right]; rfl
  · intro x y d
    rw [framePlanePair,h.plane_right,framePair_right_right]; rfl
  · exact fun x y => framePair_swap σ a hs _ _
  · intro x hx
    have hz : e (0,x) = 0 := by
      apply eq_of_framePair_eq σ a ha
      intro z
      obtain ⟨y,rfl⟩ := e.surjective z
      rw [← framePair_swap σ a hs (e (0,x)),h.pairing hs,hx]
      simp [framePair]
    exact congrArg Prod.snd (e.map_eq_zero_iff.mp hz)

/-- The chosen representative admits perpendicular binary coordinates at every
level whose value is a unit. -/
theorem exists_frameSplitting [Nontrivial B] [Module.Finite ℚ B] (hi : IsUnit (i : B)) :
    ∃ e : V ≃ₗ[ℚ] V, IsFrameSplitting σ (a : B) i (frameRepresentative σ a i).val e := by
  by_cases he : i = a
  · subst i
    rw [frameRepresentative_coeff]
    exact ⟨LinearEquiv.refl ℚ V,rfl,fun _ _ => rfl,fun x => by simp [framePair]⟩
  let t := (2:ℚ)⁻¹ • (i:B)
  have ht : t + t = (i:B) := by
    rw [← two_smul ℚ, smul_inv_smul₀ two_ne_zero]
  have hs : σ t = t := by unfold t; rw [σ.apply_smul,sub_eq_zero.mp i.property,LinearMap.id_apply]
  let f : V →ₗ[ℚ] V := {
    toFun x := (x.2.1,x.1+x.2.2,t*x.1-t*x.2.2)
    map_add' := by intros; ext <;> simp [mul_add] <;> abel
    map_smul' := by intros; ext <;> simp [smul_add,smul_sub] }
  have hp (x) : framePair σ a (0,1,t) (f x) = (i:B)*x.1 := by
    simp only [framePair,f,LinearMap.coe_mk,AddHom.coe_mk,σ.apply_zero,σ.apply_one,hs,
      zero_mul,one_mul,zero_add,mul_add]
    rw [← ht,add_mul]; abel
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    have h1 : x.1 = 0 := hi.mul_left_cancel (by rw [← hp,hx]; simp [framePair])
    have h2 : x.2.1 = 0 := congrArg Prod.fst hx
    have h3 : x.1 + x.2.2 = 0 := congrArg (fun z : V => z.2.1) hx
    rw [h1,zero_add] at h3
    exact Prod.ext h1 (Prod.ext h2 h3)
  rw [show (frameRepresentative σ a i).val = (0,1,t) by simp [frameRepresentative,he,t]]
  refine ⟨LinearEquiv.ofBijective f ⟨hf,LinearMap.surjective_of_injective hf⟩,?_,?_,hp⟩
  · change f (1,0,0) = _
    simp [f]
  · intro x d
    change f (frameRight d x) = frameRight d (f x)
    simp [f,frameRight,mul_assoc,add_mul,sub_mul]

section Extension
variable (R : Type) [CommRing R] [Algebra ℚ R]
local notation "D" => (R ⊗[ℚ] B)
local notation "W" => (D × D × D)

private theorem extension_eq [Module.Finite ℚ B] {M : Type} [AddCommGroup M] [Module R M]
    (f g : W →ₗ[R] M) (h : ∀ x : V, f (frameExtension R x) = g (frameExtension R x)) (y : W) :
    f y = g y := by
  have he : f = g := by
    apply (extendedFrameBasis (finBasis ℚ V) R).ext
    intro j
    rw [extendedFrameBasis_apply,h]
  rw [he]

private def rightFixed (d : D) : W →ₗ[R] W where
  toFun := frameRight d
  map_add' := frameRight_add d
  map_smul' := by intros; simp [frameRight]

private def rightVariable (x : W) : W →ₗ[R] W where
  toFun y := frameRight y.1 x
  map_add' := by intros; simp [frameRight,mul_add]
  map_smul' := by intros; simp [frameRight]

theorem IsFrameSplitting.extension [Module.Finite ℚ B] {m : V} {e : V ≃ₗ[ℚ] V}
    (h : IsFrameSplitting σ (a : B) i m e) :
    IsFrameSplitting (σ.baseChange R) (1 ⊗ₜ[ℚ] (a:B)) (1 ⊗ₜ[ℚ] (i:B)) (frameExtension R m)
      (extendFrameEquiv R e) := by
  let E := extendFrameEquiv R e
  constructor
  · rw [← h.first, ← extendFrameEquiv_extension]
    simp [frameExtension]; rfl
  · intro x d
    suffices he : ∀ y : W, E (frameRight y.1 x) = frameRight y.1 (E x) from he (d,0,0)
    intro y
    refine extension_eq R (E.toLinearMap.comp (rightVariable R x))
      (rightVariable R (E x)) ?_ y
    intro v
    let z := (frameExtension R v).1
    refine extension_eq R (E.toLinearMap.comp (rightFixed R z))
      ((rightFixed R z).comp E.toLinearMap) ?_ x
    intro u
    have hu (p : V) : frameRight z (frameExtension R p) = frameExtension R (frameRight v.1 p) := by
      simp [z,frameExtension,frameRight,Algebra.TensorProduct.tmul_mul_tmul]
    change E (frameRight z (frameExtension R u)) = frameRight z (E (frameExtension R u))
    unfold E
    rw [hu,extendFrameEquiv_extension,extendFrameEquiv_extension,hu,h.right]
  · intro x
    let L : W →ₗ[R] D := {
      toFun y := (1 ⊗ₜ[ℚ] (i:B)) * y.1
      map_add' := by intros; simp [mul_add]
      map_smul' := by intros; simp }
    refine extension_eq R (((framePairLinear (σ.baseChange R) (1 ⊗ₜ[ℚ] (a:B)))
      (frameExtension R m)).comp E.toLinearMap) L ?_ x
    intro u
    change framePair _ _ _ (extendFrameEquiv R e (frameExtension R u)) =
      (1 ⊗ₜ[ℚ] (i:B)) * (1 ⊗ₜ[ℚ] u.1)
    rw [extendFrameEquiv_extension, framePair_extension, h.pair,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]

end Extension

end Langlands.Global.WeilSiegel
