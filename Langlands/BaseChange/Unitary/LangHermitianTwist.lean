import Langlands.BaseChange.Unitary.LangGeneralLinear
import Langlands.BaseChange.Unitary.LangHermitianTwistStatement

/-! # Integral Lang surjectivity for Hermitian Frobenius -/

noncomputable section

open IsLocalRing Matrix ValuativeRel Langlands.GroupTheory Langlands.UnitaryDiscriminant
open Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

private theorem langSurjective_conj_mul {G : Type*} [Group G] {T : MulAut G}
    (hT : LangSurjective T) (J : G) : LangSurjective (MulAut.conj J * T) := by
  intro a
  obtain ⟨c, hc⟩ := hT J
  obtain ⟨y, hy⟩ := hT (a * J)
  have hTc : T c = c * J := inv_mul_eq_iff_eq_mul.mp hc
  refine ⟨c⁻¹ * y, ?_⟩
  change (c⁻¹ * y)⁻¹ * (J * T (c⁻¹ * y) * J⁻¹) = a
  rw [map_mul, map_inv, hTc, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]
  calc
    _ = (y⁻¹ * T y) * J⁻¹ := by group
    _ = a := by rw [hy, mul_inv_cancel_right]

/-- Every positive-power Lang map of Hermitian Frobenius is onto. -/
theorem langSurjective_hermitianTwist : LangSurjectiveHermitianTwistStatement := by
  intro F _ _ _ _ n J hJ
  let S := generalLinearArithmeticFrobenius F n
  let D : MulAut (GL (Fin n) (Integers F)) := inverseTransposeAut
  let T := D * S
  let σ := hermitianTwist F n J
  have hcomm (g : GL (Fin n) (Integers F)) : S (D g) = D (S g) :=
    (invTranspose_map (arithmeticFrobenius F).toRingHom g).symm
  have hT2 (g : GL (Fin n) (Integers F)) : T (T g) = S (S g) := by
    change D (S (D (S g))) = _
    rw [hcomm]
    exact invTranspose_invTranspose _
  have hTJ : T J = J⁻¹ := by
    apply inv_injective
    rw [inv_inv]
    exact Units.ext hJ
  have hsq : σ ^ 2 = S ^ 2 := by
    rw [pow_two, pow_two]
    apply MulEquiv.ext
    intro g
    change J * T (J * T g * J⁻¹) * J⁻¹ = S (S g)
    rw [map_mul, map_mul, map_inv, hTJ, inv_inv, hT2]
    simp [mul_assoc]
  refine ⟨hsq, ?_⟩
  have heven (r : ℕ) : σ ^ (2 * r) = S ^ (2 * r) := by rw [pow_mul, hsq, ← pow_mul]
  have hodd (r : ℕ) : σ ^ (2 * r + 1) = MulAut.conj J * (D * S ^ (2 * r + 1)) := by
    rw [pow_succ', heven, pow_succ' S]
    simp only [σ, hermitianTwist, S, D, mul_assoc]
  intro m hm
  obtain ⟨r, hr | hr⟩ := Nat.even_or_odd' m
  · rw [hr, heven]
    exact langSurjective_generalLinear F n (2 * r) (hr ▸ hm)
  · rw [hr, hodd]
    apply langSurjective_conj_mul
    intro a
    obtain ⟨b, hb⟩ := (langSurjective_arithmeticFrobenius_matrix F n (2 * r + 1)
      (Nat.zero_lt_succ _)).2 a
    refine ⟨b, ?_⟩
    change b⁻¹ * invTranspose ((S ^ (2 * r + 1)) b) = a
    rw [generalLinearArithmeticFrobenius_pow_apply]
    exact hb

end Langlands.BaseChange.Unitary
