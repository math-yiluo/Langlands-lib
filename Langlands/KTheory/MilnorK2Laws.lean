import Langlands.KTheory.MilnorK2LawsStatement
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-!
# Sign laws of Steinberg symbols; universal property and functoriality of symbolic Milnor K₂

For a Steinberg symbol `s` on a field `F` with values in a commutative group:
`SteinbergSymbol.neg_self` is `s a (-a) = 1` and `SteinbergSymbol.mul_swap` is the skew
symmetry `s a b * s b a = 1` (Milnor, *Introduction to Algebraic K-Theory* (1971), §11, the
discussion after Corollary 11.3, printed pp. 94–95).

For the symbolic group `MilnorK2 F`: homomorphisms out of it that agree on the symbols
`{a, b}` are equal (`MilnorK2.hom_ext`), so `MilnorK2.lift s` is the unique homomorphism
taking `{a, b}` to `s a b` (`MilnorK2.existsUnique_lift`, Milnor's Corollary 11.3, printed
p. 94), and the change of field `MilnorK2.map` preserves identities and composition
(`MilnorK2.map_id`, `MilnorK2.map_comp`). The eight laws of this module together prove
`MilnorK2LawsStatement` (`milnorK2LawsStatement_holds`).
-/

open scoped TensorProduct

namespace Langlands.KTheory

universe u v w x

variable {F : Type u} {A : Type v} [Field F] [CommGroup A]

namespace SteinbergSymbol

/-- A Steinberg symbol is trivial on `(a, -a)`: for `a ≠ 1` put `b = 1 - a⁻¹`; then
`s a⁻¹ b = 1`, hence `s a b = 1`, and `a + (-a) * b = 1` gives `s a (-a) = 1`. -/
theorem neg_self (s : SteinbergSymbol F A) (a : Fˣ) : s a (-a) = 1 := by
  by_cases ha : a = 1
  · subst a
    let t : Fˣ →* A := MonoidHom.mk' (fun x => s x (-1)) fun x y =>
      s.map_mul_left x y (-1)
    exact t.map_one
  have hi : 1 - (↑a⁻¹ : F) ≠ 0 := by
    intro h
    apply ha
    exact inv_eq_one.mp (Units.ext (sub_eq_zero.mp h).symm)
  let b : Fˣ := Units.mk0 _ hi
  let t : Fˣ →* A := MonoidHom.mk' (fun x => s x b) fun x y => s.map_mul_left x y b
  have hb : s a b = 1 := by
    have hinv : t a⁻¹ = 1 := s.steinberg_mk0 a⁻¹ hi
    rwa [map_inv, inv_eq_one] at hinv
  have hc : (a : F) + (↑((-a) * b) : F) = 1 := by
    change (a : F) + -(a : F) * (1 - ↑a⁻¹) = 1
    rw [Units.val_inv_eq_inv_val]
    calc
      (a : F) + -(a : F) * (1 - (a : F)⁻¹) = (a : F) * (a : F)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ a.ne_zero
  simpa only [s.map_mul_right, hb, mul_one] using s.steinberg a ((-a) * b) hc

/-- A Steinberg symbol is skew-symmetric: `s a b * s b a = 1`. -/
theorem mul_swap (s : SteinbergSymbol F A) (a b : Fˣ) : s a b * s b a = 1 := by
  have h := s.neg_self (a * b)
  rw [s.map_mul_left, ← neg_mul a b, s.map_mul_right, s.neg_self a, one_mul,
    neg_mul a b, ← mul_neg a b, s.map_mul_right, s.neg_self b, mul_one] at h
  exact h

/-- Skew symmetry in the form `s b a = (s a b)⁻¹`. -/
theorem swap (s : SteinbergSymbol F A) (a b : Fˣ) : s b a = (s a b)⁻¹ :=
  eq_inv_of_mul_eq_one_right (s.mul_swap a b)

end SteinbergSymbol

namespace MilnorK2

/-- Two homomorphisms out of `MilnorK2 F` that agree on all symbols `{a, b}` are equal. -/
theorem hom_ext {f g : MilnorK2 F →* A}
    (h : ∀ a b : Fˣ, f (symbol F a b) = g (symbol F a b)) : f = g := by
  apply MonoidHom.ext
  intro x
  obtain ⟨t, rfl⟩ := ofTensor_surjective x
  let y := Multiplicative.toAdd t
  change f (ofTensor F (Multiplicative.ofAdd y)) = g (ofTensor F (Multiplicative.ofAdd y))
  induction y using TensorProduct.inductionOn with
  | tmul a b => exact h a.toMul b.toMul
  | add a b ha hb => simp only [ofAdd_add, map_mul, ha, hb]

/-- A homomorphism out of `MilnorK2 F` whose values on symbols are those of the Steinberg
symbol `s` is `MilnorK2.lift s`. -/
theorem eq_lift (s : SteinbergSymbol F A) {f : MilnorK2 F →* A}
    (hf : ∀ a b : Fˣ, f (symbol F a b) = s a b) : f = lift s :=
  hom_ext fun a b => (hf a b).trans (lift_symbol s a b).symm

/-- Every Steinberg symbol is induced by a unique homomorphism out of `MilnorK2 F`. -/
theorem existsUnique_lift (s : SteinbergSymbol F A) :
    ∃! f : MilnorK2 F →* A, ∀ a b : Fˣ, f (symbol F a b) = s a b :=
  ⟨lift s, lift_symbol s, fun _ hf => eq_lift s hf⟩

/-- The change of field along the identity is the identity. -/
@[simp] theorem map_id (F : Type u) [Field F] :
    map (RingHom.id F) = MonoidHom.id (MilnorK2 F) := by
  apply hom_ext
  intro a b
  rfl

/-- The change of field is compatible with composition. -/
theorem map_comp {G : Type w} {H : Type x} [Field G] [Field H] (f : F →+* G) (g : G →+* H) :
    map (g.comp f) = (map g).comp (map f) := by
  apply hom_ext
  intro a b
  rfl

end MilnorK2

/-- The laws of `MilnorK2LawsStatement`, in the order of its eight clauses. -/
theorem milnorK2LawsStatement_holds : MilnorK2LawsStatement.{u, v, w, x} :=
  ⟨fun _ _ _ _ s a => s.neg_self a,
    fun _ _ _ _ s a b => s.mul_swap a b,
    fun _ _ _ _ s a b => s.swap a b,
    fun _ _ _ _ _ _ h => MilnorK2.hom_ext h,
    fun _ _ _ _ s _ hf => MilnorK2.eq_lift s hf,
    fun _ _ _ _ s => MilnorK2.existsUnique_lift s,
    fun F _ => MilnorK2.map_id F,
    fun _ _ _ _ _ _ f g => MilnorK2.map_comp f g⟩

end Langlands.KTheory
