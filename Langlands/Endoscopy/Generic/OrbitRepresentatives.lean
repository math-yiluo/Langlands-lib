import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Semiconj.Units
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Data.Set.Finite.Basic

/-! # Choosing nilpotent representatives while fixing one matrix -/

namespace Langlands.Endoscopy.Generic.OrbitRepresentatives
open MulAction

theorem choose {A V : Type} [Ring A] (G : Subgroup Aˣ) [MulAction G V]
    (M : V → A) (act : ∀ (g : G) x, M (g • x) = g.val.val * M x * (g.val⁻¹).val)
    (fin : (Set.range (fun x : {x // IsNilpotent (M x)} => orbit G x.val)).Finite)
    (n : ℕ) (Q : V → Prop)
    (normal : ∀ x, IsNilpotent (M x) → M x ^ n ≠ 0 → ∃ g : G, Q (g • x))
    (X : V) (hx : IsNilpotent (M X)) (hn : M X ^ n ≠ 0) (hq : Q X) :
    ∃ (O : Type) (_ : Fintype O) (i₀ : O) (Z : O → V), Z i₀ = X ∧
      (∀ i, IsNilpotent (M (Z i)) ∧ M (Z i) ^ n ≠ 0 ∧ Q (Z i)) ∧
      (∀ y, (IsNilpotent (M y) ∧ M y ^ n ≠ 0) ↔ ∃! i, y ∈ orbit G (Z i)) := by
  classical
  let P (x : V) := IsNilpotent (M x) ∧ M x ^ n ≠ 0
  have stable (g : G) (x : V) (h : P x) : P (g • x) := by
    obtain ⟨⟨k,hk⟩,hne⟩ := h
    refine ⟨⟨k,?_⟩,?_⟩
    · rw [act,Units.conj_pow,hk,mul_zero,zero_mul]
    · intro hz
      apply hne
      have hi : (g⁻¹).val.val * M (g • x) ^ n * ((g⁻¹).val⁻¹).val = 0 := by
        rw [hz,mul_zero,zero_mul]
      rwa [← Units.conj_pow, ← act, inv_smul_smul] at hi
  let D := {x // P x ∧ Q x}
  let f : D → Set V := fun x => orbit G x.val
  have hf : (Set.range f).Finite := by
    apply fin.subset
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨x.val,x.property.1.1⟩,rfl⟩
  let O := Set.range f
  let x₀ : D := ⟨X,⟨hx,hn⟩,hq⟩
  let i₀ : O := ⟨f x₀,x₀,rfl⟩
  let z (i : O) : D := if i = i₀ then x₀ else i.property.choose
  have horbit (i : O) : orbit G (z i).val = i.val := by
    change f (z i) = _
    unfold z
    split
    · subst i
      rfl
    · exact i.property.choose_spec
  refine ⟨O,hf.fintype,i₀,fun i => (z i).val,?_,?_,?_⟩
  · simp [z,x₀]
  · intro i
    exact ⟨(z i).property.1.1,(z i).property.1.2,(z i).property.2⟩
  · intro y
    constructor
    · intro hy
      obtain ⟨g,hg⟩ := normal y hy.1 hy.2
      let t : D := ⟨g • y,stable g y hy,hg⟩
      let i : O := ⟨f t,t,rfl⟩
      have hi : orbit G y = i.val := (orbit_smul g y).symm
      refine ⟨i,orbit_eq_iff.mp (hi.trans (horbit i).symm),?_⟩
      intro j hj
      exact Subtype.ext ((horbit j).symm.trans ((orbit_eq_iff.mpr hj).symm.trans hi))
    · rintro ⟨i,⟨g,rfl⟩,_⟩
      exact stable g _ (z i).property.1

end Langlands.Endoscopy.Generic.OrbitRepresentatives
