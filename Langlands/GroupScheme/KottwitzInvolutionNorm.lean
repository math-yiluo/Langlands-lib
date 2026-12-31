import Langlands.GroupScheme.KottwitzLinearStabilization
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.IntermediateField.Basic

/-! # Stabilization by the norm associated with a field involution -/

noncomputable section
universe u
namespace Langlands.GroupScheme.KottwitzHilbert

variable {K L : Type u} [Field K] [CharZero K] [Field L] [Algebra K L]

private theorem involutionCoordinates (τ : L ≃ₐ[K] L) (hn : τ ≠ 1) (ht : τ ^ 2 = 1) :
    ∃ (E : IntermediateField K L) (d : Eˣ) (e : (E × E) ≃ₗ[K] L), ∀ z : E × E,
      E.val (z.1 ^ 2 - (d : E) * z.2 ^ 2) = e z * τ (e z) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hτ (x : L) : τ (τ x) = x := by
    rw [pow_two] at ht
    exact congrArg (fun a : L ≃ₐ[K] L => a x) ht
  let E := (AlgHom.equalizer τ.toAlgHom (AlgHom.id K L)).toIntermediateField (by
    intro x hx
    change τ x = x at hx
    change τ x⁻¹ = x⁻¹
    rw [map_inv₀, hx])
  have fix (a : E) : τ (a : L) = a := a.property
  obtain ⟨x, hx⟩ : ∃ x : L, τ x ≠ x := by
    by_contra! h
    exact hn (AlgEquiv.ext h)
  let w := x - τ x
  have hw : w ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hw' : τ w = -w := by simp only [w, map_sub, hτ, neg_sub]
  let d₀ : E := ⟨w ^ 2, show τ (w ^ 2) = w ^ 2 by rw [map_pow, hw', neg_sq]⟩
  have hd₀ : d₀ ≠ 0 := fun h => pow_ne_zero 2 hw (congrArg Subtype.val h)
  let d := Units.mk0 d₀ hd₀
  let a (y : L) : E := ⟨(y + τ y) / 2, by
    change τ ((y + τ y) / 2) = _
    rw [map_div₀, map_add, hτ, map_ofNat, add_comm]
    rfl⟩
  let b (y : L) : E := ⟨(y - τ y) / (2 * w), by
    change τ ((y - τ y) / (2 * w)) = _
    rw [map_div₀, map_sub, hτ, map_mul, map_ofNat, hw', mul_neg, ← neg_sub y, neg_div_neg_eq]
    rfl⟩
  let e : (E × E) ≃ₗ[K] L :=
    { toFun z := (z.1 : L) + (z.2 : L) * w
      invFun y := (a y, b y)
      map_add' := by
        intro z z'
        change ((z.1 : L) + z'.1) + ((z.2 : L) + z'.2) * w = _
        ring
      map_smul' := by
        intro r z
        change r • (z.1 : L) + r • (z.2 : L) * w = r • ((z.1 : L) + z.2 * w)
        rw [smul_add, smul_mul_assoc]
      left_inv := by
        rintro ⟨u, v⟩
        apply Prod.ext <;> apply Subtype.ext
        · change ((u + v * w : L) + τ (u + v * w)) / 2 = (u : L)
          rw [map_add, map_mul, fix, fix, hw']
          ring
        · change ((u + v * w : L) - τ (u + v * w)) / (2 * w) = (v : L)
          rw [map_add, map_mul, fix, fix, hw']
          field_simp
          ring
      right_inv := by
        intro y
        change (y + τ y) / 2 + (y - τ y) / (2 * w) * w = y
        field_simp
        ring }
  refine ⟨E, d, e, fun z => ?_⟩
  change (z.1 : L) ^ 2 - w ^ 2 * (z.2 : L) ^ 2 = (z.1 + z.2 * w) * τ (z.1 + z.2 * w)
  rw [map_add, map_mul, fix, fix, hw']
  ring

variable [FiniteDimensional K L] {V W : Type u} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem LinearStabilization.of_involution {f : V → K} {g : W → K}
    (τ : L ≃ₐ[K] L) (c : Kˣ) (hn : τ ≠ 1) (ht : τ ^ 2 = 1)
    (hc : ¬ ∃ y : L, y * τ y = algebraMap K L (c : K))
    (i : (V × L) ≃ₗ[K] (W × L))
    (hi : ∀ z : V × L, f z.1 + c.val * Algebra.trace K L (z.2 * τ z.2) =
      g (i z).1 + Algebra.trace K L ((i z).2 * τ (i z).2)) :
    LinearStabilization 1 f g := by
  obtain ⟨E, d, e, he⟩ := involutionCoordinates τ hn ht
  let t := Units.map (algebraMap K E).toMonoidHom c⁻¹
  have ht' : E.val (t : E) = (algebraMap K L (c : K))⁻¹ := by
    change E.val (algebraMap K E (↑(c⁻¹) : K)) = _
    rw [Units.val_inv_eq_inv_val, AlgHom.commutes, map_inv₀]
  have hnt : ¬ ∃ x y : E, x ^ 2 - (d : E) * y ^ 2 = (t : E) := by
    rintro ⟨x, y, h⟩
    apply hc
    refine ⟨(e (x, y))⁻¹, ?_⟩
    rw [map_inv₀, ← mul_inv, ← he]
    change (E.val (x ^ 2 - (d : E) * y ^ 2))⁻¹ = _
    rw [h, ht', inv_inv]
  let l := (c : K) • (Algebra.trace K L).comp E.val.toLinearMap
  have hl (x : E) : l x = (c : K) * Algebra.trace K L (E.val x) := rfl
  have hs : Function.Surjective l := by
    have h1 : l 1 ≠ 0 := by
      rw [hl, map_one, ← map_one (algebraMap K L), Algebra.trace_algebraMap]
      exact mul_ne_zero c.ne_zero (by simp [Module.finrank_pos.ne'])
    intro x
    exact ⟨(x / l 1) • (1 : E), by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h1]⟩
  refine .step l hs d t hnt ?_
  let a := (LinearEquiv.refl K V).prodCongr e
  let b := (LinearEquiv.refl K W).prodCongr e
  have h : LinearStabilization 0 (fun z : V × L => f z.1 + (c : K) * Algebra.trace K L (z.2 * τ z.2))
      (fun z : W × L => g z.1 + Algebra.trace K L (z.2 * τ z.2)) := .isometry i hi
  have h' := h.reparam a b
  have hright (z : E × E) : l ((t : E) * (z.1 ^ 2 - (d : E) * z.2 ^ 2)) =
      Algebra.trace K L (e z * τ (e z)) := by
    rw [hl, map_mul, ht', he, ← map_inv₀, ← Algebra.smul_def, map_smul, smul_eq_mul,
      mul_inv_cancel_left₀ c.ne_zero]
  unfold extendForm
  simpa only [Units.val_one, one_mul, hright, hl, he, Function.comp_def] using! h'

end Langlands.GroupScheme.KottwitzHilbert
