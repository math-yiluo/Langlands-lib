# Equivalence of representations with corresponding Hecke characters

The module `Langlands.Representation.Hecke.PullbackCharacterEquivalence` (namespace
`Langlands.Hecke`) proves that two irreducible smooth representations whose Hecke characters
correspond under a measure-preserving isomorphism of groups are equivalent.

## Declarations

- `cornerAction_comp_pullback`: let `d : G' ≃ₜ* G` carry the Haar measure `μ'` to `μ` and the
  compact open subgroup `K'` onto `K`. For a smooth representation `ρ` of `G` and an element `e`
  of the Hecke algebra of `(G, K)`, the corner action of the pullback of `e` along `d`
  (`HeckeAlgebra.Corner.pullback`) on a `K'`-fixed vector of `ρ ∘ d` is the corner action of `e`
  on the same vector, viewed as a `K`-fixed vector of `ρ` (from `integratedAction_pullback`).
- `nonempty_equiv_of_heckeCharacter_pullback`: in this setting, let `ρ₁` be an irreducible
  smooth representation of `G'` and `ρ₂` one of `G`, with nonzero vectors fixed by `K'` and by `K`
  on which the Hecke algebras act by characters `χ₁` and `χ₂`. If `χ₂ = χ₁ ∘ pullback`, then `ρ₂`
  is equivalent to `ρ₁ ∘ d⁻¹`.

## Proof

Every element of the Hecke algebra of `(G', K')` is a pullback (`pullback_surjective`). By
`cornerAction_comp_pullback`, the pullback of `e` acts on the fixed vector of `ρ₂ ∘ d` by
`χ₂(e) = χ₁(pullback e)`, as on the fixed vector of `ρ₁`. Hence the two corner actions vanish
on the same elements, and `nonempty_equiv_of_cornerAction_eq_zero_iff` gives `ρ₁ ≃ ρ₂ ∘ d`;
composing with `d⁻¹` gives the stated equivalence.
