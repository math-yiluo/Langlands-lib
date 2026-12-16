import Langlands.Endoscopy.Parameter.ArthurColumns
import Langlands.Endoscopy.Parameter.WeilParity

/-! # Recovering parity from an Arthur tensor product -/

noncomputable section
namespace Langlands.Endoscopy.Parameter.GlobalGL
open Matrix
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] {k : LocalKind} {m n : ℕ+}
    {φ : LRep k G m} {ψ : AHom k G (m.val * n.val)} {D : ConjugationData (LSource k G)}
    {B : LinearMap.BilinForm ℂ (Fin (m.val * n.val) → ℂ)}

/-- Pair the first and last monomial columns, keeping the order of the arguments. -/
def extremalPairing (B : LinearMap.BilinForm ℂ (Fin (m.val * n.val) → ℂ)) :
    LinearMap.BilinForm ℂ (Fin m → ℂ) :=
  B.comp (arthurColumn (0 : Fin n)) (arthurColumn (0 : Fin n).rev)

namespace TensorFormula
variable (h : TensorFormula m n φ ψ)
    (hB : IsInvariantPairing (D.prodTrivial SL₂) ψ B)

private theorem torus_ne_one (r : Fin n) (hr : r ≠ (0 : Fin n).rev) :
    (2 : ℂ) ^ (n.val - 1) * (2 ^ (n.val - 1 - r.val) / 2 ^ r.val) ≠ 1 := by
  intro he
  rw [← mul_div_assoc, ← pow_add, div_eq_one_iff_eq (pow_ne_zero r.val (by norm_num : (2 : ℂ) ≠ 0))] at he
  have hn : (2 : ℕ) ^ (n.val - 1 + (n.val - 1 - r.val)) = 2 ^ r.val := by exact_mod_cast he
  have := (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective hn
  apply hr
  apply Fin.ext
  rw [Fin.val_rev, Fin.val_zero]
  omega

omit [TopologicalSpace G] in
include hB in
private theorem invariant_second (a : SL₂) (v w : Fin (m.val * n.val) → ℂ) :
    B ((ψ (1,a)).val *ᵥ v) ((ψ (1,a)).val *ᵥ w) = B v w := by
  have he := hB.2 (1,a) v w
  change B ((ψ (D.c 1,a)).val *ᵥ v) _ = _ at he
  rwa [map_one] at he

include h hB in
theorem column_zero (r : Fin n) (hr : r ≠ (0 : Fin n).rev) (x y : Fin m → ℂ) :
    B (arthurColumn (0 : Fin n) x) (arthurColumn r y) = 0 := by
  have he := invariant_second hB arthurTorus (arthurColumn (0 : Fin n) x) (arthurColumn r y)
  rw [h.act_torus, h.act_torus, Fin.val_zero, tsub_zero, pow_zero, div_one,
    map_smul B, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc] at he
  by_contra hn
  exact torus_ne_one r hr (mul_right_cancel₀ hn (he.trans (one_mul _).symm))

include h hB in
theorem invariant_extremal : IsInvariantPairing D φ.val (extremalPairing (n := n) B) := by
  constructor
  · apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
    intro x hx
    apply column_injective (0 : Fin n)
    rw [map_zero]
    apply hB.1.1
    intro y
    rw [← sum_column (m := m) (n := n) y, map_sum]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : r = (0 : Fin n).rev
    · subst r
      exact hx _
    · exact h.column_zero hB r hr _ _
  · intro g x y
    change B (arthurColumn (0 : Fin n) _) (arthurColumn (0 : Fin n).rev _) = _
    rw [← h.act_first, ← h.act_first]
    exact hB.2 (g,1) _ _

include h in
theorem parity_first {ε : ℂ} (hp : HasParity (D.prodTrivial SL₂) ψ ε) :
    HasParity D φ.val (ε * (-1) ^ (n.val - 1)) := by
  obtain ⟨hs, B, hi, ht⟩ := hp
  refine ⟨?_, extremalPairing (n := n) B, h.invariant_extremal hi, ?_⟩
  · rcases Nat.even_or_odd (n.val - 1) with e | e
    · rwa [e.neg_one_pow, mul_one]
    · rw [e.neg_one_pow]
      rcases hs with rfl | rfl <;> simp
  intro x y
  have hw := invariant_second hi arthurWeyl (arthurColumn (0 : Fin n).rev y)
    (arthurColumn (0 : Fin n) ((φ.val D.d).val *ᵥ x))
  rw [h.act_weyl, h.act_weyl, Fin.rev_rev, Fin.val_rev, Fin.val_zero, zero_add,
    pow_zero, one_smul, map_smul, LinearMap.smul_apply, smul_eq_mul] at hw
  change B (arthurColumn (0 : Fin n) x) (arthurColumn (0 : Fin n).rev y) =
    _ * B (arthurColumn (0 : Fin n) y) (arthurColumn (0 : Fin n).rev _)
  rw [ht, mul_assoc, hw]
  change ε * B _ ((ψ (D.d,1)).val *ᵥ _) = _
  rw [h.act_first]

end TensorFormula
end Langlands.Endoscopy.Parameter.GlobalGL
