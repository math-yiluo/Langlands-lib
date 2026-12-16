import Langlands.Ngo.Nonstandard.ReflectionComparisonProof
import Mathlib.RingTheory.Flat.Basic

/-! # The Weyl isomorphism on a nonstandard pair -/

noncomputable section

open Langlands.Endoscopy.Nonstandard
open RootPairing (weylGroup)

namespace Langlands.Ngo.Nonstandard

private def rationalAction (D : BasedDatum) : D.datum.weylGroup →* (D.XQ ≃ₗ[ℚ] D.XQ) where
  toFun w := ((RootPairing.Equiv.weightHom D.datum) w.val).baseChange ℤ ℚ _ _
  map_one' := by rw [Subgroup.coe_one, map_one, LinearEquiv.baseChange_one]
  map_mul' x y := by rw [Subgroup.coe_mul, map_mul, LinearEquiv.baseChange_mul]

private lemma action_faithful {D : BasedDatum} {v w : D.datum.weylGroup}
    (h : ∀ x, rationalAction D v x = rationalAction D w x) : v = w := by
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective D.datum
  apply LinearEquiv.ext
  intro x
  apply Module.Flat.tensorProduct_mk_injective ℤ D.X ℚ
  exact h (ratMap D.X x)

/-- A multiplicative relation containing the identity pair has a partner for every
Weyl element as soon as it has one for each reflection. -/
private lemma extend_from_reflections (D : BasedDatum) {G : Type*} [Group G]
    (R : D.datum.weylGroup → G → Prop) (hone : R 1 1)
    (hmul : ∀ {a b c d}, R a b → R c d → R (a * c) (b * d))
    (hgen : ∀ i, ∃ b, R (weylGroup.ofIdx D.datum i) b) :
    ∀ a, ∃ b, R a b := by
  rintro ⟨a, ha⟩
  refine weylGroup.induction D.datum (pred := fun w hw => ∃ b, R ⟨w, hw⟩ b)
    hgen ⟨1, hone⟩ ?_ ha
  rintro x y hx hy ⟨b, hb⟩ ⟨d, hd⟩
  exact ⟨b * d, hmul hb hd⟩

private def paired {A B : BasedDatum} (ψ : Isogeny A B)
    (a : A.datum.weylGroup) (b : B.datum.weylGroup) : Prop :=
  ∀ x, rationalAction A a (ψ.pull x) = ψ.pull (rationalAction B b x)

variable {A B : BasedDatum} {ψ : Isogeny A B}

private lemma paired_one (ψ : Isogeny A B) : paired ψ 1 1 := by
  intro x
  rw [map_one, map_one]
  rfl

private lemma paired_mul {a c : A.datum.weylGroup} {b d : B.datum.weylGroup}
    (h : paired ψ a b) (k : paired ψ c d) : paired ψ (a * c) (b * d) := by
  intro x
  rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, k x, h]

private lemma paired_reflection {i : A.I} {j : B.I} (h : MatchesRootLine ψ i j) :
    paired ψ (weylGroup.ofIdx A.datum i) (weylGroup.ofIdx B.datum j) :=
  reflectionComparison ψ i j h

private lemma partner_right (ψ : Isogeny A B) : ∀ a, ∃ b, paired ψ a b := by
  apply extend_from_reflections A (paired ψ) (paired_one ψ) paired_mul
  intro i
  have h : ℚ ∙ ratMap A.X (A.datum.root i) ∈
      (fun x => ℚ ∙ ψ.pull x) '' B.roots Set.univ := by
    rw [ψ.roots]
    exact ⟨_, ⟨i, Set.mem_univ _, rfl⟩, rfl⟩
  obtain ⟨_, ⟨j, _, rfl⟩, hij⟩ := h
  exact ⟨_, paired_reflection (i := i) (j := j) hij⟩

private lemma partner_left (ψ : Isogeny A B) : ∀ b, ∃ a, paired ψ a b := by
  apply extend_from_reflections B (fun b a => paired ψ a b) (paired_one ψ)
    (fun h k => paired_mul h k)
  intro j
  have h : ℚ ∙ ψ.pull (ratMap B.X (B.datum.root j)) ∈
      (fun x => ℚ ∙ x) '' A.roots Set.univ := by
    rw [← ψ.roots]
    exact ⟨_, ⟨j, Set.mem_univ _, rfl⟩, rfl⟩
  obtain ⟨_, ⟨i, _, rfl⟩, hji⟩ := h
  exact ⟨_, paired_reflection (i := i) (j := j) hji.symm⟩

private lemma unique_right {a : A.datum.weylGroup} {b d : B.datum.weylGroup}
    (h : paired ψ a b) (k : paired ψ a d) : b = d := by
  apply action_faithful
  exact fun x => ψ.pull.injective ((h x).symm.trans (k x))

private lemma unique_left {a c : A.datum.weylGroup} {b : B.datum.weylGroup}
    (h : paired ψ a b) (k : paired ψ c b) : a = c := by
  apply action_faithful
  intro y
  obtain ⟨x, rfl⟩ := ψ.pull.surjective y
  exact (h x).trans (k x).symm

/-- Conjugating the rational character actions determines a unique Weyl group isomorphism. -/
theorem weylComparison {A B : BasedDatum} (ψ : Isogeny A B) : WeylComparisonStatement ψ := by
  choose f hf using partner_right ψ
  choose g hg using partner_left ψ
  let e : A.datum.weylGroup ≃* B.datum.weylGroup :=
    { toFun := f
      invFun := g
      left_inv := fun a => unique_left (hg (f a)) (hf a)
      right_inv := fun b => unique_right (hf (g b)) (hg b)
      map_mul' := fun a c => unique_right (hf (a * c)) (paired_mul (hf a) (hf c)) }
  refine ⟨e, hf, ?_⟩
  intro e' he'
  exact MulEquiv.ext fun a => unique_right (ψ := ψ) (a := a) (b := e' a) (he' a) (hf a)

end Langlands.Ngo.Nonstandard
