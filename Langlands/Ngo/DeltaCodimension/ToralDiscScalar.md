# Pullback squares for the split invariant coordinates

The lemmas in `Langlands.Ngo.DeltaCodimension.ToralDisc` supply the affine
part of the [proof of `ToralDiscStatement`](ToralDiscProof.md). They use
[scalar extension of split toral invariants](../ToralScalarExtensionProof.md)
and the tensor description of polynomial algebras.

For commutative rings `k` and `K`, `scalar_square` turns a `K`-algebra
identification of `K ⊗[k] A` with `B` into a pullback of spectra. The
hypothesis on `1 ⊗ f` identifies the prescribed ring homomorphism from
`A` with the second tensor inclusion. The other inclusion is the structure
map of `B` over `K`. The proof transports the pushout of rings along the
given isomorphism and applies `Spec`.

For a field extension and a finite Weyl group, `base_square` applies this
lemma to the invariant algebra using `toralScalarExtension` and flatness.
For a further field `Ω` over `k`, `exists_arc` uses `base_square` for `k → Ω`
to lift a point of the split quotient over `k` with values in `Ω⟦t⟧`.
The second projection of the lift says exactly that its ring map preserves
constants. To compare successive extensions, `scalar_comp` first compares
the two maps on toral linear functions by the universal property of the
symmetric algebra and then restricts to invariants.

For generators `F` over `K`, `coords` inverts their polynomial presentation,
reindexes variables by `ULift`, and extends coefficients to the power series
ring. The generator calculation is `coords_generator`. To prove
`coords_square`, tensor the reindexed presentation with the power series
ring, compose with `MvPolynomial.algebraTensorAlgEquiv`, and compute on
`1 ⊗ f` to apply `scalar_square`.
