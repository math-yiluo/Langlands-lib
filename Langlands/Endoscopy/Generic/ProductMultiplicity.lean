import Langlands.Endoscopy.Generic.Product

/-! # Total Whittaker multiplicity one on a product -/

namespace Langlands.Endoscopy.Generic
open Whittaker MixedProductTensor

universe g h v w i j

/-- Exactly one member admits a Whittaker form and any nonzero such form spans. -/
def UnitMultiplicity {G : Type g} [Group G] (U : Subgroup G) (χ : U →* ℂˣ)
    {I : Type i} {V : I → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (π : ∀ i, Representation ℂ G (V i)) : Prop :=
  (∀ i, ∀ Ω ℓ : functionals U χ (π i), Ω.val ≠ 0 → ∃ b : ℂ, ℓ = b • Ω) ∧
  ∃! i, Nontrivial (functionals U χ (π i))

/-- Tensoring two families of total multiplicity one preserves that property. -/
def ProductMultiplicityStatement : Prop :=
  ∀ {G : Type g} {H : Type h} [Group G] [Group H]
    (U : Subgroup G) (N : Subgroup H) (χ : U →* ℂˣ) (ψ : N →* ℂˣ)
    {I : Type i} {J : Type j} {V : I → Type v} {W : J → Type w}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
    (π : ∀ i, Representation ℂ G (V i)) (σ : ∀ j, Representation ℂ H (W j)),
    UnitMultiplicity U χ π → UnitMultiplicity N ψ σ →
      UnitMultiplicity (U.prod N) (prodCharacter χ ψ)
        (fun p : I × J => external (π p.1) (σ p.2))

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.ProductMultiplicityStatement
