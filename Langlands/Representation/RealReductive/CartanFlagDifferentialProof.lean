import Langlands.Representation.RealReductive.CartanFlagDifferentialStatement
import Langlands.Representation.RealReductive.CartanFlagVelocityProof

/-! # Inverting the differential of the flag equations -/

open Module Langlands.LinearAlgebra.WeightedBasis
set_option autoImplicit false
noncomputable section
namespace Langlands.RealReductive

universe u v
namespace FlagDifferential
section Lie
variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]
local notation "E" => Module.End ℂ L
local notation "ad" => LieAlgebra.ad ℂ L

private theorem inv_apply (N : Eˣ) (x : L) : (N⁻¹).val (N.val x) = x := by
  rw [← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]

private theorem apply_inv (N : Eˣ) (x : L) : N.val ((N⁻¹).val x) = x := by
  rw [← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply]

private theorem derivation (N : Eˣ) (D : E)
    (hn : ∀ x y, N.val ⁅x, y⁆ = ⁅N.val x, N.val y⁆)
    (hd : ∀ x y, D ⁅x, y⁆ = ⁅D x, N.val y⁆ + ⁅N.val x, D y⁆) (x y : L) :
    ((N⁻¹).val * D) ⁅x, y⁆ = ⁅((N⁻¹).val * D) x, y⁆ + ⁅x, ((N⁻¹).val * D) y⁆ := by
  simp only [Module.End.mul_apply]
  apply_fun N.val using fun _ _ he => by simpa only [inv_apply] using congrArg (N⁻¹).val he
  rw [apply_inv, hd, map_add, hn, hn, apply_inv, apply_inv]

private theorem move_ad (N : Eˣ) (hn : ∀ x y, N.val ⁅x, y⁆ = ⁅N.val x, N.val y⁆) (x : L) :
    ad x * N.val = N.val * ad ((N⁻¹).val x) := by
  apply LinearMap.ext
  intro y
  simp only [Module.End.mul_apply, LieAlgebra.ad_apply, hn, apply_inv]

private theorem solve_upper (K T : Eˣ) (a U : E) (x V : L)
    (hK : ∀ x y, K.val ⁅x, y⁆ = ⁅K.val x, K.val y⁆)
    (hT : ∀ x y, T.val ⁅x, y⁆ = ⁅T.val x, T.val y⁆)
    (he : K.val * T.val = a * K.val)
    (hd : K.val * ad x * T.val + K.val * U = a * ad V * K.val + a * (K.val * ad x)) :
    U = T.val * ad ((K⁻¹).val V + x - (T⁻¹).val x) := by
  rw [mul_assoc, move_ad T hT, mul_assoc a, move_ad K hK, ← mul_assoc a, ← he,
    ← mul_assoc a, ← he, mul_assoc, mul_assoc, ← mul_add, ← mul_add] at hd
  have h := congrArg (fun Z : E => (K⁻¹).val * Z) hd
  simp only [Units.inv_mul_cancel_left] at h
  rw [map_sub, map_add, mul_sub, mul_add]
  exact eq_sub_of_add_eq' h

end Lie
end FlagDifferential

open FlagDifferential
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}

namespace RealReductiveGroup.CartanRootFrame

variable (B : R.CartanRootFrame h) (f : Dual ℝ (h →ₗ[ℝ] ℂ))
local notation "L" => R.complexLieAlgebra
local notation "E" => Module.End ℂ L
local notation "w" => f ∘ B.root

private theorem lower_velocity (hh : R.IsCartanSubalgebra h) (N : Eˣ) (D : E)
    (hn : ∀ x y, N.val ⁅x, y⁆ = ⁅N.val x, N.val y⁆) (hNu : IsUpper B.b (-w) N.val)
    (hd : ∀ x y, D ⁅x, y⁆ = ⁅D x, N.val y⁆ + ⁅N.val x, D y⁆)
    (hz : ∀ z ∈ LieAlgebra.center ℂ L, D z = 0)
    (hs : ∀ i, D (B.b i) ∈ Fgt B.b (-w) ((-w) i)) :
    ∃ x ∈ supp B.b (fun i => (w) i < 0), D = N.val * LieAlgebra.ad ℂ L x := by
  have hv := (cartanFlagVelocity R h hh B (-f)).2.1
  have hstrict (i) : ((N⁻¹).val * D) (B.b i) ∈ Fgt B.b (-w) ((-w) i) :=
    (IsUpper.inv (T := N) hNu).mapsTo_fgt (hs i)
  obtain ⟨x,hx,he⟩ := hv _ (derivation N D hn hd) (fun z hz' => by
    rw [Module.End.mul_apply, hz z hz', map_zero]) hstrict
  refine ⟨x,?_,?_⟩
  · change x ∈ Fgt B.b (-w) 0 at hx
    exact supp_mono B.b (fun i hi => by simpa only [Pi.neg_apply, neg_pos] using hi) hx
  · rw [he, Units.mul_inv_cancel_left]

private theorem upper_velocity (hh : R.IsCartanSubalgebra h) (T : Eˣ) (t : L)
    (hT : IsUpper B.b w T.val) (hu : IsUpper B.b w (T.val * LieAlgebra.ad ℂ L t)) :
    t ∈ Fge B.b w 0 := by
  have ht := (IsUpper.inv (T := T) hT).mul hu
  rw [Units.inv_mul_cancel_left] at ht
  apply (cartanFlagVelocity R h hh B f).1
  intro y hy
  rw [B.space] at hy
  apply ht.mapsTo_fge
  exact supp_mono B.b (fun i hi => by simp [hi]) hy

end RealReductiveGroup.CartanRootFrame

set_option maxHeartbeats 600000 in
/-- The linearized bracket and conjugation equations force both flag velocities. -/
theorem cartanFlagDifferential (R : RealReductiveGroup A G) : CartanFlagDifferentialStatement R := by
  intro h hh B f L E w P k N T a K hK hN hT hNu hTu he hdet
  let M : E := K.val * (1 - (T⁻¹).val * P)
  have hm : IsUnit (LinearMap.det M) := by
    unfold M
    rw [map_mul]
    exact (LinearMap.isUnit_det K.val K.isUnit).mul (isUnit_iff_ne_zero.mpr hdet)
  let e := LinearMap.equivOfIsUnitDet hm
  have heq : e.toLinearMap = M := LinearMap.coe_equivOfIsUnitDet hm
  refine ⟨e,heq,?_⟩
  intro V D U hd hz hs hu hdif z
  obtain ⟨x,hx,hD⟩ := B.lower_velocity f hh N D hN hNu hd hz hs
  have hk : k.val * D = K.val * LieAlgebra.ad ℂ L x := by rw [hD, ← mul_assoc]; rfl
  rw [hk] at hdif
  let t := (K⁻¹).val V + x - (T⁻¹).val x
  have hU : U = T.val * LieAlgebra.ad ℂ L t := solve_upper K T a U x V hK hT he hdif
  have ht := B.upper_velocity f hh T t hTu (hU ▸ hu)
  have hp : P (t - x) = -x := by
    have ht0 : P t = 0 := proj_eq_zero B.b (fun _ hi => not_lt.mpr hi) ht
    rw [map_sub, ht0, show P x = x from proj_eq_self B.b hx, zero_sub]
  have hzt : z = t - x := by
    apply e.injective
    change e (e.symm V) = e.toLinearMap (t - x)
    rw [LinearEquiv.apply_symm_apply, heq]
    change V = (K.val * (1 - (T⁻¹).val * P)) (t - x)
    rw [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, Module.End.mul_apply,
      hp, map_neg, sub_neg_eq_add, show t - x + (T⁻¹).val x = (K⁻¹).val V by dsimp [t]; abel,
      apply_inv]
  rw [hzt, hp, sub_neg_eq_add, sub_add_cancel]
  refine ⟨?_,hU⟩
  rw [hD]
  apply LinearMap.ext
  intro y
  change N.val ⁅x, y⁆ = -(N.val ⁅-x, y⁆)
  rw [neg_lie, map_neg, neg_neg]

end Langlands.RealReductive
