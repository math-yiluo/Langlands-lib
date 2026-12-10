import Langlands.BaseChange.ParabolicCosetIndex
import Langlands.BushnellKutzko.SplitTypeJacquet.StandardReduction
import Langlands.Group.GL.BorelParabolicOrbits
import Langlands.Group.GL.PrincipalBlockFactorizationProof

/-! # Block factorization of the standard Iwahori -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BlockDiagonalCoset BushnellKutzko.SplitTypeJacquet GeneralLinear
  GeneralLinear.BorelParabolicOrbits ParabolicCosetIndex ValuativeRel

universe u

variable (F : Type u) [Field F] [ValuativeRel F] {n : ℕ} (B : BlockShape (n + 1))

local notation "G" => GeneralLinear (n + 1) F
local notation "S" => BlockShape.singletons (n + 1)
local notation "I" => J0 F (blkOf S)
local notation "J" => Conductor.principalLevelSubgroup F n 1

private theorem blockDiagonalClosed_standardIwahori : BlockDiagonalClosed B (I : Set G) := by
  let E (a b : Fin (n + 1)) : Set F :=
    {x | valuation F x ≤ 1 ∧ (blkOf S b < blkOf S a → valuation F x < 1)}
  have h0 (a b : Fin (n + 1)) : (0 : F) ∈ E a b :=
    ⟨by rw [map_zero]; exact zero_le, fun _ => by rw [map_zero]; exact zero_lt_one⟩
  exact blockDiagonalClosed_entrywiseSet B E E h0 h0

/-- Every element of the standard Iwahori has an opposite-radical, Levi, and
upper-radical factorization inside the Iwahori for any standard block parabolic. -/
def StandardIwahoriBlockFactorizationStatement : Prop :=
  ∀ g ∈ I, ∃ l ∈ I ⊓ B.oppositeUnipotentSubgroup F, ∃ m ∈ I ⊓ B.leviSubgroup F,
    ∃ u ∈ I ⊓ B.unipotentSubgroup F, g = l * m * u

set_option maxHeartbeats 600000 in
theorem standardIwahoriBlockFactorization : StandardIwahoriBlockFactorizationStatement F B := by
  have hJI : J ≤ I := by
    intro x hx
    obtain ⟨hxK, hxred⟩ := (mem_principalLevel_one_iff x).mp hx
    exact (red_mem_parabolic_iff (B := S) ⟨x, hxK⟩).mp
      (hxred ▸ ((S).parabolic 𝓀[F]).one_mem)
  intro g hg
  let x : Kint F n := ⟨g, J0_le_Kint _ hg⟩
  let p := IntegralReduction.lift 𝒪[F] n (red F n x)
  have hred : red F n p = red F n x := IntegralReduction.reduction_lift 𝒪[F] n _
  have hxS : red F n x ∈ (S).parabolic 𝓀[F] := (red_mem_parabolic_iff (B := S) x).mpr hg
  have hpI : p.val ∈ I := (red_mem_parabolic_iff (B := S) p).mp (hred.symm ▸ hxS)
  have hpS : p.val ∈ (S).parabolic F := by
    rw [BlockShape.mem_parabolic_iff] at hxS ⊢
    intro i j a b hij
    change (IntegralReduction.lift 𝒪[F] n (red F n x) : G)
      ((S).index i a) ((S).index j b) = 0
    rw [IntegralReduction.lift_apply, hxS i j a b hij, IntegralReduction.residueSection_zero]
    rfl
  let y := x * p⁻¹
  have hy : y.val ∈ J := by
    refine (mem_principalLevel_one_iff y.val).mpr ⟨y.property, ?_⟩
    change red F n (x * p⁻¹) = 1
    rw [map_mul, map_inv, hred, mul_inv_cancel]
  obtain ⟨⟨l, m₁, u₁⟩, h⟩ :=
    (B.principalLevelSubgroup_iwahoriProduct_bijective F n 1 Nat.one_pos).surjective ⟨y.val, hy⟩
  have hyEq : l.val * m₁.val * u₁.val = y.val := congrArg Subtype.val h
  let q := m₁.val * u₁.val * p.val
  have hqI : q ∈ I := mul_mem (mul_mem (hJI m₁.property.1) (hJI u₁.property.1)) hpI
  have hu₁P : u₁.val ∈ B.parabolic F := by
    obtain ⟨a, _, ha⟩ := u₁.property.2
    exact ha ▸ a.property
  have hqP : q ∈ B.parabolic F :=
    mul_mem (mul_mem (B.leviAsParabolic F ⟨_, m₁.property.2⟩).property hu₁P) (borel_le_parabolic F B hpS)
  let qP : B.parabolic F := ⟨q, hqP⟩
  let m := B.leviProjection F qP
  have hmI : B.leviEmbedding F m ∈ I :=
    leviPart_mem_of_closed B (blockDiagonalClosed_standardIwahori F B) qP hqI
  let u : B.unipotentRadical F := ⟨(B.leviInParabolic F m)⁻¹ * qP, by
    change B.leviProjection F ((B.leviInParabolic F m)⁻¹ * qP) = 1
    rw [map_mul, map_inv, B.leviProjection_section, inv_mul_cancel]⟩
  have huI : ((u : B.parabolic F) : G) ∈ I := mul_mem (inv_mem hmI) hqI
  refine ⟨l.val, ⟨hJI l.property.1, l.property.2⟩, B.leviEmbedding F m, ⟨hmI, m, rfl⟩,
    u.val.val, ⟨huI, u.val, u.property, rfl⟩, ?_⟩
  have hgEq : g = y.val * p.val := (inv_mul_cancel_right g p.val).symm
  change g = l.val * B.leviEmbedding F m * ((B.leviEmbedding F m)⁻¹ * q)
  rw [mul_assoc, mul_inv_cancel_left, hgEq, ← hyEq]
  simp only [q, mul_assoc]

end Langlands.BaseChange
