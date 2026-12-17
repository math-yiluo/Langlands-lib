import Langlands.Endoscopy.Outer.PinnedPhaseStatement

/-! # The reduced Whittaker weight and leading germs on the split ray -/

namespace Langlands.Endoscopy.Outer
open Filter

universe u v w

private theorem weight_eventually_one {Q G F : Type w} [Field F] [TopologicalSpace F]
    {Δ : WhittakerFactors Q G} {a b : ℕ} {t : ℕ → Q} {δ : ℕ → G}
    {z : ℕ → Fin (a + b) → Fˣ} (h : Δ.Pinned a b t δ z) :
    ∀ᶠ k in atTop, Δ.weight (t k) (δ k) = 1 := by
  obtain ⟨hz, ⟨e, he, hmul⟩, hi, ⟨N, arg, hii⟩, χ, hχ, hiii⟩ := h
  have heps : Δ.epsilon = 1 := by rw [he, hmul, div_self']
  filter_upwards [hi, hii, hiii, hz.eventually hχ] with k hsplit hroots hpair hval
  simp [WhittakerFactors.weight, heps, hsplit, hroots, hpair, hval]

private theorem leading_eq_one_of_splitFormula {R : Type v} {X : Type u} [TopologicalSpace X]
    {A : Germs R X} {ray : R → ℕ → R} {split : R} {weight : ℕ → ℂ}
    (laws : A.Laws ray) (formula : A.SplitFormula ray split weight)
    (hw : ∀ᶠ n in atTop, weight n = 1) : A.leading split = 1 := by
  obtain ⟨⟨f, hreg, hother⟩, expand, hom, small, _⟩ := laws
  obtain ⟨S, hS⟩ := formula
  obtain ⟨k, hk⟩ := (expand f).exists
  obtain ⟨n, hn, hsplit, hweight⟩ := ((small split k).and ((hS f).and hw)).exists
  apply mul_right_cancel₀ hreg
  simpa [hom, hother, hweight] using (hk _ hn).symm.trans hsplit

/-- Both corrected Whittaker conventions give unit weight eventually, and
all three orbital families have unit leading germ at the split parameter. -/
theorem pinnedPhase : PinnedPhaseStatement := by
  intro Q G F _ _ R X Y Z _ _ _ A B C ray split Δ a b t δ z hA hB hC hp hSA hSB hSC
  have hw := weight_eventually_one hp
  exact ⟨hw, leading_eq_one_of_splitFormula hA hSA hw,
    leading_eq_one_of_splitFormula hB hSB (Eventually.of_forall fun _ => rfl),
    leading_eq_one_of_splitFormula hC hSC (Eventually.of_forall fun _ => rfl)⟩

end Langlands.Endoscopy.Outer
