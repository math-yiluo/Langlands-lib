# Finite vectors of a coordinatewise action

Let a group `K` act on `PiLp 2 E` through a complex-linear representation `ρ`.
Suppose the `i`th coordinate of `ρ(k)x` is `τᵢ(k)xᵢ` for every `k` and `x`.
The index set is finite. The underlying linear identification of `PiLp 2 E`
with the product of the `Eᵢ` intertwines `ρ` with
`HarishChandraPair.piRepresentation τ`. The product finite-vector lemmas
then give `isFiniteVector_piLp_iff`. Each coordinate projection maps the
orbit span onto the span of the coordinate orbit, which is finite-dimensional
when the original orbit span is finite-dimensional. Conversely, the orbit
span is contained in the product of the finite-dimensional coordinate orbit
spans.

`finiteVectorsPiLpEquiv` restricts the product identification to the
finite vectors, and `finiteVectorsPiLpEquiv_intertwines` identifies their
group action with the product of the coordinate finite-vector actions.
`finiteVectorsPiLpLie` transports the product of prescribed Lie actions
through this linear equivalence. The coordinate formula extends to the
enveloping algebra by lifting an element to the tensor algebra and checking
scalars, Lie generators, sums, and products.

When each pair of coordinate actions satisfies the Harish-Chandra module
axioms for the same pair `(𝔤, K)`, the product does as well by
`HarishChandraPair.IsGKModule.pi`. The intertwining equivalence transports
those axioms to the finite vectors of `ρ` in `isGKModule_finiteVectorsPiLpLie`.

`isAdmissibleGKModule_piLp` takes a `K`-intertwiner from a continuous
finite-dimensional matrix representation to `ρ` and projects it to each
coordinate. The resulting linear map to the product of coordinate
intertwiner spaces is injective, so admissibility of every `τᵢ` implies
admissibility of `ρ`.
