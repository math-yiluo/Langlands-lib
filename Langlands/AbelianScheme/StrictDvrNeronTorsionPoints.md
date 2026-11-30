# Extending rational generic torsion points to a Néron model

Let `V → W` be a local homomorphism of DVRs that preserves a uniformizer and
has separable residue extension, with fraction fields `K` and `L` forming a
commutative square. Let `f : X → Spec V` satisfy the Néron extension property
`NeronUniqueExtension V K f`: for every smooth `V`-scheme, restriction of
`V`-morphisms into `X` to generic fibres is bijective. Let `Y` be finite étale over `K` with a
morphism `j : Y → X` over `V`. `exists_extend_neron_point_of_finiteEtale`
extends every `L`-point `x` of `Y` over `K` to a `W`-point of `X` over `V`
whose restriction to `L` is `x ≫ j`. It is applied to the finite étale
`n`-torsion of the generic fibre of a Néron model.

The point `x` factors through a finite separable intermediate field of
`L / K`. The extension uses an étale neighbourhood over `V` with that field
as generic fibre, followed by the map from `Spec W` to the neighbourhood.

The proof takes the image of the global-sections algebra in `L` under the
point's evaluation homomorphism. It is finite over `K` and is a domain, so
it is a field. As a quotient of a finite étale `K`-algebra, it is formally
unramified and hence separable over `K`. The factoring point over this
intermediate field is obtained by affine duality and checked on sections.

`exists_etale_fractionRing_factorization` constructs the required
neighbourhood. Localization at the nonzero elements of `V` gives the ring
pushout and thus the actual generic-fibre pullback of its spectrum. The
Néron mapping property gives a morphism from the étale neighbourhood.
Its projection to the model agrees with the prescribed map on the generic
fibre. Composing with `Spec W` gives the desired extension and the stated
restriction equation. The construction is the point extension needed for
the specialization diagram of Bosch, Lütkebohmert and Raynaud,
*Néron Models* (1990), §7.4, Theorem 5, printed pp. 183–184 (PDF pp. 190–191).
The registered source is `bosch-lutkebohmert-raynaud-1990-neron-models`,
SHA-256 `16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`.
