import Langlands.Representation.RealReductive.ZuckermanPairingDescent

/-! # Reversal of exterior products and conjugate argument pairs -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman.CochainFamily

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]

local notation "C" => CochainFamily L V

/-- Sign of the reversal permutation in each exterior degree. -/
def reversalSign : ℕ → ℂ
  | 0 => 1
  | n+1 => (-1)^n * reversalSign n

/-- Multiply each component by the sign of argument reversal. -/
def reversal : Module.End ℂ C where
  toFun f n := reversalSign n • f n
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' c f := funext fun n => smul_comm (reversalSign n) c (f n)

theorem reversal_homogeneous {q : ℕ} (f : L [⋀^Fin q]→ₗ[ℂ] V) :
    reversal (homogeneous q f) = reversalSign q • homogeneous q f := by
  funext n
  change reversalSign n • homogeneous q f n = reversalSign q • homogeneous q f n
  by_cases hn : n = q
  · rw [hn]
  rw [homogeneous_ne _ hn, smul_zero, smul_zero]

theorem ins_reversal (X : L) (f : C) : ins X (reversal f) = parity (reversal (ins X f)) := by
  funext n
  change (reversalSign (n+1) • f (n+1)).curryLeft X =
    (-1 : ℂ)^n • reversalSign n • (f (n+1)).curryLeft X
  rw [reversalSign, AlternatingMap.curryLeft_smul, LinearMap.smul_apply, smul_smul]

theorem ins_swap (X Y : L) (f : C) : ins X (ins Y f) = -ins Y (ins X f) := by
  have h := ins_ins (X+Y) f
  rw [ins_add, ins_add, map_add, map_add, ins_ins, ins_ins, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

variable (σ : L →ₗ⋆[ℂ] L) (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)

/-- Real diagonal of the exterior pairing with reversal in the first factor. -/
def reversedValue (l : List L) (f : C) : ℝ := (exteriorPair σ B l (reversal f) f).re

theorem reversedValue_nil (f : C) : reversedValue σ B [] f = (B (f 0 Fin.elim0) (f 0 Fin.elim0)).re := by
  change (B ((reversalSign 0 • f 0) Fin.elim0) (f 0 Fin.elim0)).re = _
  rw [reversalSign, one_smul]

/-- The two mixed terms for a conjugate pair split after adding and subtracting
the double contraction. -/
theorem reversedValue_pair (X Y : L) (hX : σ X = Y) (hY : σ Y = X) (l : List L) (f : C) :
    reversedValue σ B (X :: Y :: l) f =
      reversedValue σ B l (ins X f) - reversedValue σ B l (ins Y f) +
      (reversedValue σ B l (f - ins Y (ins X f)) - reversedValue σ B l (f + ins Y (ins X f))) / 2 := by
  unfold reversedValue
  simp only [exteriorPair_cons, hX, hY, ins_reversal, ins_parity, map_neg, parity_parity,
    ins_swap X Y f, map_sub, map_add, LinearMap.neg_apply, LinearMap.add_apply,
    LinearMap.sub_apply, Complex.add_re, Complex.neg_re, Complex.sub_re]
  ring

/-- Vanishing of all evaluations on ordered sublists. -/
def VanishesOn : List L → C → Prop
  | [], f => f 0 Fin.elim0 = 0
  | X :: l, f => VanishesOn l f ∧ VanishesOn l (ins X f)

namespace VanishesOn

variable {l : List L} {f g : CochainFamily L V}

theorem zero (l : List L) : VanishesOn l (0 : C) := by
  induction l with
  | nil => rfl
  | cons X l ih => rw [VanishesOn, map_zero]; exact ⟨ih, ih⟩

theorem add (hf : VanishesOn l f) (hg : VanishesOn l g) : VanishesOn l (f + g) := by
  induction l generalizing f g with
  | nil =>
    rw [VanishesOn] at *
    change f 0 Fin.elim0 + g 0 Fin.elim0 = 0
    rw [hf, hg, zero_add]
  | cons X l ih =>
    rw [VanishesOn] at *
    rw [map_add]
    exact ⟨ih hf.1 hg.1, ih hf.2 hg.2⟩

theorem smul (hf : VanishesOn l f) (c : ℂ) : VanishesOn l (c • f) := by
  induction l generalizing f with
  | nil =>
    rw [VanishesOn] at *
    change c • f 0 Fin.elim0 = 0
    rw [hf, smul_zero]
  | cons X l ih =>
    rw [VanishesOn] at *
    rw [map_smul]
    exact ⟨ih hf.1, ih hf.2⟩

theorem neg (hf : VanishesOn l f) : VanishesOn l (-f) := by simpa using hf.smul (-1)

theorem of_add_sub (ha : VanishesOn l (f + g)) (hs : VanishesOn l (f - g)) :
    VanishesOn l f ∧ VanishesOn l g := by
  have aux {a b : C} (h : VanishesOn l (a + b)) (h' : VanishesOn l (a - b)) : VanishesOn l a := by
    have he : (2 : ℂ)⁻¹ • (a + b + (a - b)) = a := by module
    exact he ▸ (h.add h').smul (2 : ℂ)⁻¹
  exact ⟨aux ha hs, aux (add_comm f g ▸ ha) (by simpa using hs.neg)⟩

theorem ins_mem (hf : VanishesOn l f) {X : L} (hX : X ∈ l) : VanishesOn l (ins X f) := by
  induction l generalizing f with
  | nil => simp at hX
  | cons Y l ih =>
    rw [VanishesOn] at hf ⊢
    rcases List.mem_cons.mp hX with rfl | h
    · rw [ins_ins]; exact ⟨hf.2, zero l⟩
    rw [ins_swap Y X]
    exact ⟨ih hf.1 h, (ih hf.2 h).neg⟩

theorem constant (hf : VanishesOn l f) : f 0 Fin.elim0 = 0 := by
  induction l with
  | nil => exact hf
  | cons X l ih => rw [VanishesOn] at hf; exact ih hf.1

theorem eq_zero {s : LieSubalgebra ℂ L} (hf : VanishesOn l f)
    (hs : ∀ X ∈ s, ins X f = 0) (hl : s.toSubmodule ⊔ Submodule.span ℂ {X | X ∈ l} = ⊤) : f = 0 := by
  have he (n : ℕ) (g : C) (hg : VanishesOn l g) (ht : ∀ X ∈ s, ins X g = 0) : g n = 0 := by
    induction n generalizing g with
    | zero =>
      apply AlternatingMap.ext
      intro x
      rw [Subsingleton.elim x Fin.elim0]
      exact hg.constant
    | succ n ih =>
      apply AlternatingMap.ext
      intro x
      have hm (X : L) : VanishesOn l (ins X g) := by
        have hx : X ∈ s.toSubmodule ⊔ Submodule.span ℂ {X | X ∈ l} := by rw [hl]; trivial
        obtain ⟨Y, hY, Z, hZ, rfl⟩ := Submodule.mem_sup.mp hx
        rw [ins_add, ht Y hY, zero_add]
        clear hx
        induction hZ using Submodule.span_induction with
        | mem A hA => exact hg.ins_mem hA
        | zero =>
          have hz : ins (0 : L) g = 0 := funext fun n => map_zero (g (n+1)).curryLeft
          rw [hz]; exact zero l
        | add A B _ _ ha hb => rw [ins_add]; exact ha.add hb
        | smul c A _ ha => rw [ins_smul]; exact ha.smul c
      have ht' (X : L) (Y : L) (hy : Y ∈ s) : ins Y (ins X g) = 0 := by
        rw [ins_swap, ht Y hy, map_zero, neg_zero]
      have hn := ih _ (hm (x 0)) (ht' (x 0))
      have h := congrArg (fun a : L [⋀^Fin n]→ₗ[ℂ] V => a (Fin.tail x)) hn
      change g (n+1) (Fin.cons (x 0) (Fin.tail x)) = 0 at h
      rwa [Fin.cons_self_tail] at h
  exact funext fun n => he n f hf hs

end VanishesOn
end Langlands.RealReductive.Zuckerman.CochainFamily
