# Identifying the regular centralizer by the root conditions

`Langlands.Ngo.cameralFactorization` proves `CameralFactorizationStatement`,
the factorization in B. C. Ngô, *Le lemme fondamental pour les algèbres de
Lie*, Proposition 2.4.7 (pp. 36–37). For every comparison \(j\) normalized
by conjugation, the proof produces an isomorphism from the affine point
functor of the regular centralizer \(J\) to the root subfunctor of \(J^1\).
Composing its forward map with the inclusion gives \(j\) on all test
algebras.

## The image

The proof applies `IsComparison.mem_rootPoints_of_components` with
`kostantCentralizerComponents`. At a geometric point fixed by a reflection,
the corresponding root value squares to one. On the centralizer fibre its
two possible signs give open and closed loci. Every connected component
meets the image of the centre, where `IsComparison.center_root` gives
value one. This yields the membership proof `hm` needed to define
`Cameral.factor j hm`. The underlying compatibility with constant central
sections is `IsComparison.center_eq_constantSection`.

## The inverse

`IsComparison.unique_regularIso` gives invertibility away from the
discriminant for the given \(j\). The split torus gives integral coordinates
for the cocharacters, and the perfect pairing gives the requisite freeness
and finiteness for the characters. The proof uses the full lattices,
including central directions. `toralCoverFree` gives flatness of the toral
algebra over the invariants. Applying `cameralRootOpen` to `fixedModel hc`
gives a smooth affine group representing the root functor. The regular
centralizer is also affine and flat.

These are the inputs of `Cameral.Wall.inverse_of_landing`. At each root
prime the proof translates the toral vector by a root vector to enter the
regular locus. After a faithfully flat extension it can conjugate the
translate to the Kostant section. The root congruence cancels the
denominator in the conjugation formula, so the inverse extends there.
Divisibility at all root primes then gives extension over flat test
algebras. Applying this argument to the representing algebras gives an
inverse on arbitrary test algebras, including nonreduced ones.

Finally `asIso` packages the factor as an isomorphism and
`Cameral.factor_inclusion` gives the required equality.
