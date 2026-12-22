# Root restriction along a partial split component

Let the split part of \(Q\) be contained in the split part of a
theta-stable Cartan \(\mathfrak h\). Write \(T\) for `partialLeviCartan`,
the intersection with the Lie algebra of the connected zero Levi.
`partialLeviProjection` sends \(Y\) to \(Y-\operatorname{splitProj}_Q Y\)
in \(T\). It is left inverse to inclusion and kills the chosen split part.
Consequently extending a form via this projection inverts restriction
on forms vanishing there.

`isCartanRoot_partialLevi_iff` proves that this correspondence preserves
and detects roots. The argument generalizes the root-space comparison in
`CartanLeviRoots` from the entire split part to any such \(Q\). The
complexified inclusion is injective by flatness. The bracket with each
split vector vanishes on its image, so the direct sum decomposition of
the Cartan identifies the eigenvector equations there. Conversely any
root vector for a weight vanishing on the split part commutes with that
part. It is also trace-orthogonal to it, since the complex trace form
pairs a root space only with the opposite weight space and the root is
nonzero. Taking real and imaginary parts puts both components in the zero
Levi, which gives a preimage of the root vector.

Two consequences are used for real triples. Strong orthogonality is
preserved because the same comparison applies to sums and differences.
For a restricted triple, the negative coroot roots correspond exactly to
ambient negative coroot roots vanishing on the chosen split part. The
bijection extends forms by zero and preserves evaluation on the coroot.
`ncard_negativeCorootRoots_partialLevi` computes the resulting cardinality.
