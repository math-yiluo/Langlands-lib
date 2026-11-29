import Langlands.Covering.KazhdanPatterson.BruhatCocycle

/-! # The unipotent identities of the Bruhat factor cocycle -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)

universe u v

/-- Banks–Levy–Sepanski, §2, Proposition 4(a)–(c), for the type A Bruhat section. -/
def BruhatUnipotentCocycleStatement : Prop :=
  ∀ {F : Type u} [Field F] {W : Type v} [Group W] {m : ℕ}
    {A : Type u} [CommGroup A] {q : W →* SpecialLinearGroup (Fin m) F}
    (L : BruhatLiftData q) (ρ : q.ker →* A) (hq : q.ker ≤ Subgroup.center W),
    let σ := L.factorCocycle ρ hq
    (∀ (g : SpecialLinearGroup (Fin m) F) (a : slUpperUnipotent m F),
      σ (g, a.val) = 1 ∧ σ (a.val, g) = 1) ∧
    (∀ (a b : slUpperUnipotent m F) (g h : SpecialLinearGroup (Fin m) F),
      σ (a.val * g, h * b.val) = σ (g, h)) ∧
    (∀ (a : slUpperUnipotent m F) (g h : SpecialLinearGroup (Fin m) F),
      σ (g * a.val, h) = σ (g, a.val * h))

end Langlands.KazhdanPatterson
