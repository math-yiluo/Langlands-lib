# The Iwasawa valuation on the unitary chart

The unitary cocharacter lattice is the kernel of the multiplier exponent on
the similitude cocharacter lattice. Evaluating a cocharacter in this kernel at
the rational prime gives a point of the unitary torus. The inclusion of the
kernel induces `unitaryCocharacterAlgebraInclusion` on group algebras.

At a rational prime unramified in the CM field, the unitary Iwasawa decomposition
gives, for every local unitary point `g`, an element `k` of the unitary level
`K₀` with `gk` in the unitary Borel subgroup. Thus `gk` is a Borel
representative of the left coset `gK₀`. The valuation of `g` is the similitude
torus valuation of the diagonal part of `gk`, which has multiplier one. Hence
it has multiplier exponent zero, and the similitude Iwasawa valuation restricts
to the unitary lattice. The restriction inherits from the similitude valuation
its invariance under right multiplication by `K₀`, `ν(gk) = ν(g)`, and its
additivity under left multiplication by the Borel subgroup,
`ν(bg) = ν(b) + ν(g)`.

For an unramified character, its value on the diagonal part of a Borel element
equals its value on the cocharacter point of that valuation. The integral torus
factor in the similitude factorization also has multiplier one and lifts to
the intersection of the unitary torus and the unitary level, on which the
character is trivial. The general
`IwasawaValuation.satake` construction gives the unitary chart transform, the
unnormalized coset sum `∑_{q ∈ G₀/K₀} a(q) [ν q]` without Cartier's
half-modulus factor. Evaluating each monomial `[λ]` at `ξ(λ(p))` then gives
`unitarySatakeCharacter`.
