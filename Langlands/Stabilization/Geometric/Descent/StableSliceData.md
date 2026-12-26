# The two stable orbits at a rational representative

Arthur, *A stable trace formula II. Global descent*, §1, pp. 13–14,
describes the stable unipotent coordinate up to the product of the
local component groups. Corollary 2.2(b), p. 25, (2.9), uses the orbit
of the rational points of the global component scheme. This distinction
matters when a local orbit contains several global orbits.

`StableSliceData` takes a rational semisimple lift in a quasi-split
component and a `GlobalDescendant` with a specified quasi-split
component. The latter models the preimage of the neutral centralizer
of the projected point. Its localization supplies the local descendant.
The tests, basis and elliptic coefficients use the original character
on the torus with its descendant embeddings. The Jordan slice is
required to respect the global embedding and its central torus, and the
chosen ambient index must be a stable label of this slice. The slice's
local lift projects to the localization of the global quotient point.
No equality of the two lifts upstairs is required. Compatibility of the
stable unipotent family, germ transport and the basis condition on the
slice are hypotheses.

The local quasi-split condition in `StableLabels` and `stableAutomorphism`
give surjectivity of the projection from pairs of components and
rational automorphisms. Inverting the stable Jordan equivalence gives
`orbit`. Choosing a preimage of this orbit gives `coordinate`.
The evaluation lemma for the equivalence proves `jordan`, and equality
of transported forms identifies all possible coordinates with precisely
this local orbit in `jordan_iff`.

For a supplied unipotent label $a$, `valueAt` uses `normalizedOrbit`
to sum the descendant's stable elliptic coefficients at the distinct
indices in the **global** orbit of $a$. It divides by the number of
rational points of the component scheme of the quotient centralizer.
`valueAt_eq` gives invariance on that global orbit. If the quotient has
simply connected derived group, the full centralizer of the projected
semisimple point is connected by `semisimpleCentralizer`, so the result
is the one stable coefficient at $a$. The construction does not assert
invariance between different global orbits inside the local orbit or
include the weight (1.7).
