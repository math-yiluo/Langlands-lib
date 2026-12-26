import Langlands.Endoscopy.Real.ProductRealRotationModel

/-! # Weyl transport on the rho cover in signed coordinates -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open RealReductive RealReductive.RealReductiveGroup
open scoped RealReductive

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) {s : Shape} {F : Frame R 𝔥 P s}
  (hind : LinearIndependent ℝ F.form)

local notation "H" => R.cartanSubgroup 𝔥
local notation "N" => Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)
local notation "W" => R.cartanWeylGroup 𝔥
local notation "B" => R.rhoCover 𝔥 P
local notation "hh" => IsCompactCartan.isThetaStableCartan R ht
local notation "wm" => rhoCoverWeylMap hc hh hP
local notation "ε" => cartanWeylSignature hc hh (P := P)

/-- Inverse conjugation by a real normalizer element in frame coordinates. -/
def RealizesMove (F : Frame R 𝔥 P s) (n : N) (p : Move s) : Prop :=
  ∀ t : H, F.values (R.cartanConj 𝔥 n t) = act p (F.values t)

include hc ht in
theorem continuous_coverFactor (F : Frame R 𝔥 P s) : Continuous (fun y : B => (F.coverFactor y : ℂ)) := by
  have hg := F.ellipticCharacter_genuine (Q := P) hc ht 0
  rw [F.ellipticCharacter_self hc ht] at hg
  have he : (fun y : B => (F.coverFactor y : ℂ)) = (fun y => (F.weightLift 0 y : ℂ)) := by
    funext y
    simp [weightLift_values]
  rw [he]
  exact Units.continuous_val.comp hg.1

variable [PreconnectedSpace (R.cartanSubgroup 𝔥)] {n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)} {p : Move s}

include hind

theorem RealizesMove.factor (hp : F.RealizesMove n p) (y : B) :
    (F.coverFactor (wm (n : W) y) : ℂ) * orientation p = ε (n : W) * (F.coverFactor y : ℂ) := by
  have hd := dense_strongRotation_cover hc ht (P := P) hind
  have hc' := F.continuous_coverFactor hc ht
  have hw : Continuous (wm (n : W)) := by
    rw [rhoCoverWeylMap_mk]
    exact continuous_rhoCoverWeylHom _ _ _ _
  refine Set.EqOn.closure (f := fun x => (F.coverFactor (wm (n : W) x) : ℂ) * orientation p)
    (g := fun x => ε (n : W) * (F.coverFactor x : ℂ)) ?_
    ((hc'.comp hw).mul continuous_const) (continuous_const.mul hc') (hd y)
  intro x hx
  have he := weylDenominator_rhoCoverWeylMap hc hh hP
    (fun _ h => isImaginaryCartanRoot_of_isEllipticCartan ht.isEllipticCartan h) (n : W) x
  have hval : F.values (wm (n : W) x).val.1 = act p (F.values x.val.1) := by
    rw [rhoCoverWeylMap_mk]
    exact hp _
  have hne : denominator (F.values x.val.1) ≠ 0 := by
    rw [← F.coords_toTorus hc ht]
    exact hx.1
  rw [F.weylDenominator_values hc ht hP,F.weylDenominator_values hc ht hP,hval,
    denominator_act,← mul_assoc,← mul_assoc] at he
  exact mul_right_cancel₀ hne he

include hP in
theorem RealizesMove.signature (hp : F.RealizesMove n p) : ε (n : W) = orientation p := by
  have h := hp.factor hc ht hP hind 1
  rw [map_one,mul_comm] at h
  exact (mul_right_cancel₀ (F.coverFactor 1).ne_zero h).symm

theorem RealizesMove.coverFactor_eq (hp : F.RealizesMove n p) (y : B) :
    F.coverFactor (wm (n : W) y) = F.coverFactor y := by
  have h := hp.factor hc ht hP hind y
  rw [hp.signature hc ht hP hind,mul_comm] at h
  exact Units.ext (mul_left_cancel₀ (orientation_ne p) h)

/-- The monomial changes by substitution, without any additional scalar. -/
theorem RealizesMove.weightLift {k : s.I → ℕ} (hp : F.RealizesMove n p) (C : Chamber s k)
    (b : Move s) : (F.weightLift (C.exponent b)).comp (wm (n : W)) =
      F.weightLift (C.exponent (moveSubstitution p b)) := by
  refine MonoidHom.ext fun y => Units.ext ?_
  have hv : F.values (wm (n : W) y).val.1 = act p (F.values y.val.1) := by
    rw [rhoCoverWeylMap_mk]
    exact hp _
  rw [MonoidHom.comp_apply,F.weightLift_values,F.weightLift_values,
    hp.coverFactor_eq hc ht hP hind,C.exponent_values,C.exponent_values,hv,act_moveSubstitution]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
