import Langlands.Representation.RealReductive.Sl2RootSwitchStatement
import Langlands.Representation.RealReductive.AdjointEndExp
import Mathlib.Tactic.Module

open Module Langlands.RealReductive.AdjointEnd
set_option autoImplicit false

namespace Langlands.RealReductive

universe u

namespace RootSwitch

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

attribute [local instance] normedRing normedAlgebra completeSpace

private theorem truncate (X Y : L) (h : ⁅X, ⁅X, ⁅X, Y⁆⁆⁆ = 0) :
    expAd L X Y = Y + ⁅X, Y⁆ + (2 : ℂ)⁻¹ • ⁅X, ⁅X, Y⁆⁆ := by
  let D := LieAlgebra.ad ℂ L X
  let b := finBasis ℂ L
  let ev := b.equivFun.toLinearMap.comp (LinearMap.applyₗ (R := ℂ) (M := L) (M₂ := L) Y)
  have hsum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) D).map
    ev.toAddMonoidHom ev.continuous_of_finiteDimensional
  change HasSum (fun n : ℕ => ev ((n.factorial : ℂ)⁻¹ • D ^ n)) (ev (expAd L X)) at hsum
  have hz (n : ℕ) (hn : n ∉ Finset.range 3) : ev ((n.factorial : ℂ)⁻¹ • D ^ n) = 0 := by
    have h3 : (D ^ 3) Y = 0 := by
      simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, D, LieAlgebra.ad_apply, h]
    have he : n = n - 3 + 3 := (Nat.sub_add_cancel (not_lt.mp (mt Finset.mem_range.mpr hn))).symm
    rw [map_smul, he, pow_add]
    change _ • b.equivFun ((D ^ (n-3)) ((D ^ 3) Y)) = 0
    rw [h3, map_zero, map_zero, smul_zero]
  have he := hsum.tsum_eq.symm.trans (tsum_eq_sum hz)
  have hev (T : Module.End ℂ L) : ev T = b.equivFun (T Y) := rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hev] at he
  apply b.equivFun.injective
  rw [he]
  norm_num [D, Nat.factorial, pow_two, Module.End.mul_apply, LieAlgebra.ad_apply]

private theorem x_cartan {Y E : L} {a : ℂ} (h : ⁅Y, E⁆ = a • E) (s : ℂ) :
    expAd L (s • E) Y = Y - (s * a) • E := by
  have e : ⁅s • E, Y⁆ = -((s * a) • E) := by
    rw [← lie_skew, lie_smul, h, smul_smul]
  have e' : ⁅s • E, ⁅s • E, Y⁆⁆ = 0 := by rw [e, lie_neg, lie_smul, smul_lie, lie_self, smul_zero,
    smul_zero, neg_zero]
  rw [truncate _ _ (by rw [e', lie_zero]), e', e, smul_zero, add_zero, sub_eq_add_neg]

private theorem x_self (E : L) (s : ℂ) : expAd L (s • E) E = E := by
  simpa using x_cartan (Y := E) (E := E) (a := 0) (by simp) s

private theorem x_opp {H E F : L} (ht : IsSl2Triple H E F) (s : ℂ) :
    expAd L (s • E) F = F + s • H - s ^ 2 • E := by
  have e : ⁅s • E, F⁆ = s • H := by rw [smul_lie, ht.lie_e_f]
  have e' : ⁅s • E, ⁅s • E, F⁆⁆ = -(s • s • (2 : ℂ) • E) := by
    rw [e, ← lie_skew, smul_lie, lie_smul, ht.lie_h_e_smul ℂ]
  have hz : ⁅s • E, ⁅s • E, ⁅s • E, F⁆⁆⁆ = 0 := by
    rw [e', lie_neg, lie_smul, lie_smul, lie_smul, smul_lie, lie_self]
    simp
  rw [truncate _ _ hz, e', e]
  module

private theorem weyl {H E F : L} (ht : IsSl2Triple H E F) :
    let x := fun t : ℂ => expAd L (t • E)
    let w := x (-1) * expAd L F * x (-1)
    w E = -F ∧ w F = -E ∧ ∀ (Y : L) (a : ℂ), ⁅Y, E⁆ = a • E → ⁅Y, F⁆ = -(a • F) →
      w Y = Y - a • H := by
  intro x w
  have he : expAd L F E = E + (-H) - F := by simpa using x_opp ht.symm 1
  have hf : expAd L F F = F := by simpa using x_self F 1
  have hy (Y : L) (a : ℂ) (h : ⁅Y, F⁆ = -(a • F)) : expAd L F Y = Y - (-a) • F := by
    simpa using x_cartan (E := F) (Y := Y) (a := -a) (by rw [h, neg_smul]) 1
  have hx (Y : L) (a : ℂ) (h : ⁅Y, E⁆ = a • E) : x (-1) Y = Y - (-1 * a) • E := x_cartan h _
  have hxe : x (-1) E = E := x_self E _
  have hxf : x (-1) F = F + (-1 : ℂ) • H - (-1 : ℂ) ^ 2 • E := x_opp ht _
  have hxh := hx H 2 (ht.lie_h_e_smul ℂ)
  have hyh := hy H 2 (ht.lie_lie_smul_f ℂ)
  refine ⟨?_, ?_, fun Y a hY hY' => ?_⟩
  · simp only [w, Module.End.mul_apply, hxe, he, map_add, map_neg, map_sub, hxh, hxf]
    module
  · simp only [w, Module.End.mul_apply, hxf, map_add, map_neg, map_sub, map_smul,
      he, hf, hyh, hxe, hxh]
    module
  · simp only [w, Module.End.mul_apply, hx Y a hY, map_sub, map_smul, hy Y a hY',
      he, map_add, map_neg, hxf, hxe, hxh]
    module

end RootSwitch

open RootSwitch

/-- The two rank-one multipliers on the Cartan and the opposite root line. -/
theorem sl2RootSwitch (L : Type u) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] :
    Sl2RootSwitchStatement L := by
  intro H E F ht x w s
  obtain ⟨hwe, hwf, hwy⟩ := weyl ht
  have hwh := hwy H 2 (ht.lie_h_e_smul ℂ) (ht.lie_lie_smul_f ℂ)
  have he (t) : x t E = E := x_self E t
  have hh (t) : x t H = H - (t * 2) • E := x_cartan (ht.lie_h_e_smul ℂ) t
  have hf (t) : x t F = F + t • H - t ^ 2 • E := x_opp ht t
  refine ⟨he s, hh s, hf s, ?_, ?_, fun Y a hY hY' => ?_⟩
  · rw [hf, map_sub, map_add, map_smul, map_smul, hf, he, hh]
    module
  · intro hs
    rw [Module.End.mul_apply, hf, map_sub, map_add, map_smul, map_smul, hwf, hwh, hwe,
      map_sub, map_add, map_neg, map_smul, map_smul, map_neg, map_sub, map_smul, he, hh, hf]
    calc
      _ = s ^ 2 • F + (s ^ 2 * s⁻¹ - s) • H - (1 - 2 * s * s⁻¹ + s ^ 2 * (s⁻¹) ^ 2) • E := by
        module
      _ = s ^ 2 • F := by
        rw [show s ^ 2 * s⁻¹ - s = 0 by field_simp; ring,
          show 1 - 2 * s * s⁻¹ + s ^ 2 * (s⁻¹) ^ 2 = 0 by field_simp; ring]
        module
  · have hy (t) : x t Y = Y - (t * a) • E := x_cartan hY t
    refine ⟨hy s, ?_, fun hs => ?_⟩
    · rw [hy, map_sub, map_smul, hy, he]
      module
    · rw [Module.End.mul_apply, hy, map_sub, map_smul, hwy Y a hY hY', hwe,
        map_sub, map_sub, map_smul, map_smul, map_neg, hy, hh, hf]
      calc
        _ = Y + (s * a) • F + (s * a * s⁻¹ - a) • H +
            (a * s⁻¹ - s * a * (s⁻¹) ^ 2) • E := by module
        _ = Y + (s * a) • F := by
          rw [show s * a * s⁻¹ - a = 0 by field_simp; ring,
            show a * s⁻¹ - s * a * (s⁻¹) ^ 2 = 0 by field_simp; ring]
          module

end Langlands.RealReductive
