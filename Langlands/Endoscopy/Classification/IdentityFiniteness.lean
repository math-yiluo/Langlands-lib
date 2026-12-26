import Langlands.Endoscopy.Classification.IdentityUnitary

/-! # Finiteness of a nonnegative character expansion on identity-component tests -/

noncomputable section
namespace Langlands.Endoscopy.Classification

universe g r n

/-- On a group of local points whose specified open subgroup has index one or
two, let a family of irreducible labels carry nonnegative weights, with only
finitely many nonzero terms at each identity-component test. If the resulting
sum of characters agrees on every identity-component test with a finite linear
combination of characters, then only finitely many members of the family have
nonzero weight. -/
def IdentityFinitenessStatement : Prop :=
  ∀ (L : LocalGroup.{g}),
    (L.identity.toSubgroup.index = 1 ∨ L.identity.toSubgroup.index = 2) →
    ∀ {ι : Type n} (label : ι → L.Irr.{g,r}) (w : ι → ℝ), (∀ s, 0 ≤ w s) →
    ∀ (hfin : ∀ f : L.IdentityTest,
        {s | (w s : ℂ) * L.theta (label s) f.val ≠ 0}.Finite)
      (m : ℕ) (ρ : Fin m → L.Irr.{g,r}) (c : Fin m → ℂ),
      (∀ f : L.IdentityTest, ∑ s ∈ (hfin f).toFinset, (w s : ℂ) * L.theta (label s) f.val =
        ∑ k, c k * L.theta (ρ k) f.val) →
      {s | w s ≠ 0}.Finite

end Langlands.Endoscopy.Classification
