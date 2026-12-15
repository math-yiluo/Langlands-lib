import Langlands.Global.HermitianColumnChange

/-! # Normalizing rational binary Hermitian forms -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Shimura Set
open scoped Classical

namespace Langlands.Global.WeilSiegel

variable {B : Type} [Ring B] [Algebra ℚ B] (σ : AlgebraInvolution ℚ B)
    (q : B × B → B × B → B)

/-- A nondegenerate Hermitian pairing in the right module convention. -/
structure IsHermitianColumnPair : Prop where
  add_right : ∀ x y z, q x (y + z) = q x y + q x z
  right : ∀ x y a, q x (columnRight y a) = q x y * a
  swap : ∀ x y, σ (q x y) = q y x
  nondegenerate : ∀ x, (∀ y, q x y = 0) → x = 0

/-- A hyperbolic pair with mixed value one. -/
def HyperbolicColumns (x y : B × B) : Prop := q x x = 0 ∧ q x y = 1 ∧ q y y = 0

/-- Fix a hyperbolic pair whenever there is a nonzero isotropic vector. -/
def IsColumnReference (u v : B × B) : Prop :=
  IndependentColumns u v ∧ (∀ x : B × B, x ≠ 0 → q x x = 0 → HyperbolicColumns q u v)

/-- The three entries determining a Hermitian Gram matrix. -/
def columnGramTriple (x y : B × B) : B × B × B := (q x x,q x y,q y y)

/-- Subtract half the second norm along the first column. -/
def isotropicCorrection {R D : Type} [CommRing R] [Ring D] [Algebra R D]
    (p : D × D → D × D → D) (c : R) (x y : D × D) : D × D :=
  y + columnRight x (-(c • p y y))

namespace IsHermitianColumnPair
variable {σ q} (h : IsHermitianColumnPair σ q)
include h

theorem add_left (x y z : B × B) : q (x + y) z = q x z + q y z := by
  rw [← h.swap z, h.add_right, σ.apply_add, h.swap, h.swap]

theorem left (x y : B × B) (a : B) : q (columnRight x a) y = σ a * q x y := by
  rw [← h.swap y, h.right, σ.apply_mul, h.swap]

theorem combine (x y a b : B × B) :
    q (combineColumns x y a) (combineColumns x y b) =
      σ a.1 * (q x x * b.1 + q x y * b.2) + σ a.2 * (q y x * b.1 + q y y * b.2) := by
  rw [combineColumns,combineColumns,h.add_left,h.left,h.left,h.add_right,h.add_right,
    h.right,h.right,h.right,h.right]

theorem combine_eq {x y u v : B × B} (hg : columnGramTriple q x y = columnGramTriple q u v)
    (a b : B × B) : q (combineColumns x y a) (combineColumns x y b) =
      q (combineColumns u v a) (combineColumns u v b) := by
  simp only [columnGramTriple, Prod.mk.injEq] at hg
  rw [h.combine, h.combine, ← h.swap x y, ← h.swap u v, hg.1, hg.2.1, hg.2.2]

theorem hyperbolic_correct {x y : B × B} (hx : q x x = 0) (hy : q x y = 1) :
    HyperbolicColumns q x (isotropicCorrection q (2 : ℚ)⁻¹ x y) := by
  have hyx : q y x = 1 := by rw [← h.swap,hy,σ.apply_one]
  have he : (2 : ℚ)⁻¹ • q y y + (2 : ℚ)⁻¹ • q y y = q y y := by
    rw [← smul_add, ← two_smul ℚ, inv_smul_smul₀ two_ne_zero]
  refine ⟨hx,by simp [isotropicCorrection,h.add_right,h.right,hx,hy],?_⟩
  simp only [isotropicCorrection,h.add_left,h.left,h.add_right,h.right,map_neg,
    σ.apply_smul,h.swap,hx,hy,hyx,add_zero,one_mul,mul_one,zero_mul]
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, sub_sub, he, sub_self]

theorem independent_of_hyperbolic [Nontrivial B] {x y : B × B}
    (hp : HyperbolicColumns q x y) : IndependentColumns x y := by
  have hz : q 0 y = 0 := by change q (0,0) y = 0; simpa [columnRight] using h.left 0 y 0
  refine ⟨fun he => one_ne_zero (hp.2.1.symm.trans (he ▸ hz)),?_⟩
  intro t ht
  apply one_ne_zero (α := B)
  rw [← hp.2.1, ← show columnRight x t = y from ht, h.right, hp.1, zero_mul]

variable (hdiv : ∀ a : B, a ≠ 0 → IsUnit a)
include hdiv

theorem exists_reference [Nontrivial B] : ∃ u v, IsColumnReference q u v := by
  by_cases hi : ∃ x, x ≠ 0 ∧ q x x = 0
  · obtain ⟨x,hx,hxx⟩ := hi
    have he : ∃ y, q x y ≠ 0 := by
      by_contra! hh
      exact hx (h.nondegenerate x hh)
    obtain ⟨y,hy⟩ := he
    obtain ⟨a,ha⟩ := hdiv _ hy
    have hxy : q x (columnRight y ↑a⁻¹) = 1 := by rw [h.right,← ha,a.mul_inv]
    have hh := h.hyperbolic_correct hxx hxy
    exact ⟨_,_,h.independent_of_hyperbolic hh,fun _ _ _ => hh⟩
  refine ⟨(1,0),(0,1),⟨by simp,?_⟩,fun x hx hxx => (hi ⟨x,hx,hxx⟩).elim⟩
  intro t
  simp

variable [Module.Finite ℚ B]

theorem mixed_ne_zero {x y : B × B} (hi : IndependentColumns x y) (hx : q x x = 0) :
    q x y ≠ 0 := by
  intro hxy
  apply hi.1
  apply h.nondegenerate
  intro z
  obtain ⟨a,rfl⟩ := hi.surjective hdiv z
  simp [combineColumns,h.add_right,h.right,hx,hxy]

private theorem full_change (u v : B × B) (d : B × B × B) :
    ∃ a b : B × B, ∀ x y, IndependentColumns x y → columnGramTriple q x y = d →
      columnGramTriple q (combineColumns x y a) (combineColumns x y b) = columnGramTriple q u v := by
  by_cases hex : ∃ x y, IndependentColumns x y ∧ columnGramTriple q x y = d
  · obtain ⟨z,w,hi,rfl⟩ := hex
    obtain ⟨a,ha⟩ := hi.surjective hdiv u
    obtain ⟨b,hb⟩ := hi.surjective hdiv v
    refine ⟨a,b,?_⟩
    intro x y _ hg
    rw [columnGramTriple,h.combine_eq hg,h.combine_eq hg,h.combine_eq hg,ha,hb]
    rfl
  exact ⟨0,0,fun x y hi hg => (hex ⟨x,y,hi,hg⟩).elim⟩

/-- Finitely many linear changes suffice at scale one. In the isotropic case
one right multiplier from a finite set followed by a correction suffices. -/
theorem finite_changes {u v : B × B} (href : IsColumnReference q u v) {S : Set B} (hS : S.Finite) :
    ∃ (T : Set (B × B)) (P : Set B), T.Finite ∧ P.Finite ∧
      ∀ (s : ℝ) (x y : B × B), IndependentColumns x y → q x x ∈ S → q x y ∈ S →
        (q x x ≠ 0 → s = 1 ∧ q y y ∈ S) →
        (s = 1 ∧ ∃ a ∈ T, ∃ b ∈ T, columnGramTriple q (combineColumns x y a)
          (combineColumns x y b) = columnGramTriple q u v) ∨
        (HyperbolicColumns q u v ∧ ∃ d ∈ P, columnGramTriple q x
          (isotropicCorrection q (2 : ℚ)⁻¹ x (columnRight y d)) = columnGramTriple q u v) := by
  choose a b hab using h.full_change hdiv u v
  have hd : ∀ d : B, ∃ e : B, d ≠ 0 → d * e = 1 := by
    intro d
    by_cases h : d = 0
    · exact ⟨0,fun he => (he h).elim⟩
    obtain ⟨u,rfl⟩ := hdiv d h
    exact ⟨↑u⁻¹,fun _ => u.mul_inv⟩
  choose e he using hd
  have hf := hS.prod (hS.prod hS)
  refine ⟨_,_,(hf.image a).union (hf.image b),hS.image e,?_⟩
  intro s x y hi hx hxy hy
  by_cases h₀ : q x x = 0
  · have h₁ := href.2 x hi.1 h₀
    have h₂ := h.hyperbolic_correct h₀ (show q x (columnRight y (e (q x y))) = 1 by
      rw [h.right,he _ (h.mixed_ne_zero hdiv hi h₀)])
    exact Or.inr ⟨h₁,_,⟨_,hxy,rfl⟩,by rw [columnGramTriple,columnGramTriple,
      h₁.1,h₁.2.1,h₁.2.2,h₂.1,h₂.2.1,h₂.2.2]⟩
  obtain ⟨hs,hyy⟩ := hy h₀
  have hd' : columnGramTriple q x y ∈ S ×ˢ S ×ˢ S := ⟨hx,hxy,hyy⟩
  exact Or.inl ⟨hs,_,Or.inl ⟨_,hd',rfl⟩,_,Or.inr ⟨_,hd',rfl⟩,hab _ x y hi rfl⟩

end IsHermitianColumnPair
end Langlands.Global.WeilSiegel
