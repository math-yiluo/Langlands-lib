# Every central character has a Harish-Chandra parameter

`Langlands.RealReductive.HarishChandraParameterExistenceStatement` states:
let `𝔤` be a finite-dimensional complex Lie algebra and `𝔥` a split Cartan
subalgebra (`Langlands.Algebra.HarishChandra.IsSplitCartan`). Then every
algebra character `χ : Z(𝔤) → ℂ` of the center of the universal enveloping
algebra has a parameter `Λ ∈ 𝔥^*` with `IsHarishChandraParameter 𝔥 Λ χ`.
This file states the theorem and does not prove it.

## Conventions

`IsHarishChandraParameter 𝔥 Λ χ`, from
`Langlands.Representation.RealReductive.InducedInfinitesimalCharacterStatement`,
asks for a weight basis of `𝔤` and a real-regular `X ∈ 𝔥` such that
`z − χ(z)` lies in the mirror Verma right ideal
`Langlands.Algebra.HarishChandra.vermaIdeal 𝔥 X (Λ + ρ_X)` for every central
`z`. Here `ρ_X` is the half-sum of the roots whose value at `X` has positive
real part. The Markdown page of that module explains why this is the usual
Harish-Chandra parameter: the left Verma construction with the opposite
positive roots has highest weight `Λ − ρ_{−X} = Λ + ρ_X`, and the two
projections of a central element to `U(𝔥)` agree.

`InducedInfinitesimalCharacterStatement` includes, for the complexified
Cartan subalgebra of a linear real reductive group of inner type, that each
`Λ` is the parameter of exactly one `χ`, and that two parameters give the same
`χ` exactly when they lie in one absolute Weyl orbit. The present statement is
the remaining direction, for every split Cartan subalgebra: the map from
parameters to central characters is onto.

## Hypotheses

The hypotheses are those of the Verma lemmas of
`Langlands.Algebra.HarishChandra.SplitCartanVerma` and
`Langlands.Algebra.HarishChandra.BorelIndependence`. In finite dimension,
`IsSplitCartan 𝔥` gives the root decomposition of `𝔤` under the abelian `𝔥`,
one-dimensional root spaces, an `𝔰𝔩₂`-triple for each root and a reduced root
system. A weight basis then exists (`IsSplitCartan.nonempty_weightBasis`), and
since there are finitely many roots, each a nonzero complex linear form, some
`X ∈ 𝔥` has no root value with zero real part.

These hypotheses make `𝔤` reductive. A solvable ideal of `𝔤` is a sum of weight
spaces. If it contained a root vector `e` with partner `f` and `h = [e, f]`,
`α(h) = 2`, it would contain `h` and then `[h, e] = 2e`. That puts `e` in the
derived ideal of the radical, which lies in the nilradical, where `ad` acts
nilpotently; `ad h` is not nilpotent. So the radical lies in `𝔥`, it commutes
with every root space and with `𝔥`, and it is central. Knapp's theorem for
reductive Lie algebras therefore applies.

## Source

Knapp, *Representation Theory of Semisimple Groups: An Overview Based on
Examples* (1986), Proposition 8.21, printed p. 224: every algebra homomorphism
`Z(𝔤) → ℂ` sending `1` to `1` is `χ_λ` for some `λ ∈ 𝔥^*`. The proof uses the
Harish-Chandra isomorphism of `Z(𝔤)` with the Weyl invariants of `S(𝔥)`
(Theorems 8.18 and 8.19) and the integrality of `S(𝔥)` over those invariants,
so that every character of the invariants extends to `S(𝔥)`. The parameter
`Λ` here is Knapp's `λ`; the shift by `ρ_X` in `IsHarishChandraParameter`
matches his normalization of `χ_λ`.
