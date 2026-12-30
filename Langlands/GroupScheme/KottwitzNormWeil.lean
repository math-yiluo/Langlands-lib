import Langlands.GroupScheme.KottwitzRankSignNormReductionStatement
import Langlands.Theta.WeilIndex.Invariants

/-! # Weil indices after adjoining transferred binary norm forms -/

noncomputable section
universe u
namespace Langlands.GroupScheme.KottwitzHilbert
open Theta HarmonicAnalysis LocalClassField

attribute [local instance] WeilIndex.Internal.secondCountableTopology_self
  WeilIndex.Internal.locallyCompactSpace_self WeilIndex.Internal.compactOpenExhaustion_self
  CompactOpenExhaustion.prod

/-- Pull a nontrivial unitary character back along a continuous additive surjection. -/
def pullCharacter {A B : Type*} [AddCommGroup A] [TopologicalSpace A]
    [AddCommGroup B] [TopologicalSpace B] (ψ : UnitaryAdditiveCharacter B)
    (l : A →+ B) (hl : Continuous l) (hs : Function.Surjective l) :
    UnitaryAdditiveCharacter A where
  toAddChar := ψ.toAddChar.compAddMonoidHom l
  continuous_toFun := ψ.continuous_toFun.comp hl
  nontrivial h := by
    apply ψ.nontrivial
    refine AddChar.ext _ _ fun y => ?_
    obtain ⟨x, rfl⟩ := hs y
    exact DFunLike.congr_fun h x

section Binary

variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CharZero E]

private def binary (χ : UnitaryAdditiveCharacter E) (d t : Eˣ) (p : E × E) : ℂ :=
  χ.complex ((t : E) * (p.1 ^ 2 - (d : E) * p.2 ^ 2))

omit [ValuativeRel E] [IsNonarchimedeanLocalField E] [CharZero E] in
private lemma binary_eq (χ : UnitaryAdditiveCharacter E) (d t : Eˣ) :
    binary χ d t = fun p : E × E =>
      χ.complex ((t : E) * p.1 ^ 2) * χ.complex (((-(d * t) : Eˣ) : E) * p.2 ^ 2) := by
  funext p
  rw [binary, ← AddChar.map_add_eq_mul, Units.val_neg, Units.val_mul]
  congr 1
  ring

private lemma binary_second (χ : UnitaryAdditiveCharacter E) (d t : Eˣ) :
    IsCharacterOfSecondDegree (binary χ d t) := by
  rw [binary_eq]
  exact (isCharacterOfSecondDegree_mul_sq χ t).prod (isCharacterOfSecondDegree_mul_sq χ _)

private lemma binary_index (χ : UnitaryAdditiveCharacter E) (d t : Eˣ) :
    weilIndex (binary χ d t) =
      weilIndexOne (χ.scale t) * weilIndexOne (χ.scale (-(d * t))) := by
  rw [binary_eq, weilIndex_prod (isCharacterOfSecondDegree_mul_sq χ t)
    (isCharacterOfSecondDegree_mul_sq χ (-(d * t))), weilIndexOne_scale, weilIndexOne_scale]

private lemma binary_change (χ : UnitaryAdditiveCharacter E) (d t : Eˣ)
    (ht : ¬ ∃ x y : E, x ^ 2 - (d : E) * y ^ 2 = (t : E)) :
    weilIndex (binary χ d t) = -weilIndex (binary χ d 1) := by
  have h := weilIndexOne_mul_four χ d t
  rw [(hilbertSymbol_eq_neg_one_iff d t).2 ht, weilIndexOne_scale_neg χ t] at h
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h
  rw [binary_index, binary_index, mul_one, UnitaryAdditiveCharacter.scale_one,
    weilIndexOne_scale_neg χ (d * t)]
  have h₁ := weilIndexOne_ne_zero (χ.scale t)
  have h₂ := weilIndexOne_ne_zero (χ.scale (d * t))
  rw [mul_right_comm _ _ (weilIndexOne (χ.scale (d * t))), ← div_eq_mul_inv,
    div_eq_iff h₁, neg_one_mul] at h
  rw [← div_eq_mul_inv, div_eq_iff h₂, neg_mul, h, neg_neg]

end Binary

variable {K : Type u} [Field K] [TopologicalSpace K]
  {X : Type u} [AddCommGroup X] [TopologicalSpace X]

omit [AddCommGroup X] [TopologicalSpace X] in
private lemma character_addNorm {E : Type} [Field E] (ψ : UnitaryAdditiveCharacter K)
    (f : X → K) (l : E →+ K) [TopologicalSpace E] (hl : Continuous l)
    (hs : Function.Surjective l) (d t : Eˣ) :
    (fun x => ψ.complex (addNorm f l d t x)) =
      fun x => ψ.complex (f x.1) * binary (pullCharacter ψ l hl hs) d t x.2 := by
  funext x
  rw [addNorm, AddChar.map_add_eq_mul]
  rfl

/-- An additive isometry after `k` transfers gives a relative Weil index of `(-1)^k`
for every nontrivial unitary additive character. -/
theorem NormStabilization.weilIndex_eq {k : ℕ} {f g : X → K} (h : NormStabilization k f g)
    (ψ : UnitaryAdditiveCharacter K) :
    ∀ [IsTopologicalAddGroup X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [CompactOpenExhaustion X] [T2Space X],
    (IsCharacterOfSecondDegree fun x => ψ.complex (f x))
    → (IsCharacterOfSecondDegree fun x => ψ.complex (g x)) →
    weilIndex (fun x => ψ.complex (f x)) = (-1 : ℂ) ^ k * weilIndex (fun x => ψ.complex (g x)) := by
  induction h with
  | isometry T hT =>
    intro _ _ _ _ _ _ hg
    simp only [hT, pow_zero, one_mul]
    exact weilIndex_comp_addEquiv hg T
  | @step X _ _ k f g E _ _ _ _ _ l hl hs d t ht _ ih =>
    intro _ _ _ _ _ hf hg
    let χ := pullCharacter ψ l hl hs
    have h₁ := binary_second χ d 1
    have h₂ := binary_second χ d t
    have h := ih (by rw [character_addNorm ψ f l hl hs]; exact hf.prod h₁)
      (by rw [character_addNorm ψ g l hl hs]; exact hg.prod h₂)
    rw [character_addNorm ψ f l hl hs, character_addNorm ψ g l hl hs,
      weilIndex_prod hf h₁, weilIndex_prod hg h₂, binary_change χ d t ht] at h
    apply mul_right_cancel₀ (weilIndex_ne_zero h₁)
    rw [h, pow_succ]
    ring

end Langlands.GroupScheme.KottwitzHilbert
