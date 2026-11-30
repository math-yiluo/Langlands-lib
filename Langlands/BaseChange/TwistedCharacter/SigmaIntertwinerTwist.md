# σ-intertwiners of character twists

Module `Langlands.BaseChange.TwistedCharacter.SigmaIntertwinerTwist`, namespace
`Langlands.BaseChange`.

- `SigmaIntertwiner.twist A η hη`: let `A` be an isomorphism `τ ≅ τ^σ` (`SigmaIntertwiner σ n τ`)
  and let `η` be a character of `GL_n(E)` with `η(g^σ) = η(g)`. Then the same linear map is an
  isomorphism `τ ⊗ η ≅ (τ ⊗ η)^σ`. The intertwining relation `A (η(g) τ(g)) = η(g^σ) τ(g^σ) A`
  follows from that of `A` and `η(g^σ) = η(g)`. `SigmaIntertwiner.twist_toLinearMap` records that
  the underlying linear map is unchanged.
- `Representation.Equiv.compHom e f`: an isomorphism `e` of representations of `H` gives an
  isomorphism of their pullbacks along a group homomorphism `f : G → H`, with the same linear
  equivalence.
- `twistCompEquiv η ρ f`: the pullback along `f` of the twist `ρ ⊗ η` is the twist of the pullback
  by `η ∘ f`. The two representations agree pointwise, and the equivalence is the identity.

## Provenance

These are internal compatibilities between the Library's `SigmaIntertwiner`
(`Langlands.BaseChange.TwistedCharacter`) and `Langlands.twist`. They are used to transport twisted
traces to unramified twists of a local component.
