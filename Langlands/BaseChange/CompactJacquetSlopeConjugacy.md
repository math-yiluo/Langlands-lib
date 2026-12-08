# Conjugacy between ordered slope chamber representatives

Let \(F\) be a nonarchimedean local field with its valuation-induced topology.
`CompactJacquetSlopeConjugacyStatement` asserts that two ordered slope chamber
representatives of the same regular semisimple conjugacy class in
\(\mathrm{GL}_n(F)\) have the same standard block shape. Every conjugator in
\(\mathrm{GL}_n(F)\) between them lies in that block Levi.

The proof `compactJacquetSlopeConjugacy` works in the splitting field of their
common characteristic polynomial with the valuation extending that of the
base field. Each regular semisimple block is diagonalizable there, and
`exists_blockDiagonalization_of_splits` combines the block diagonalizations.
The common characteristic polynomial determines the multiset of eigenvalue
valuations. Both diagonalizations list these valuations in increasing order
with repetitions, so the two lists coincide. The equal-valuation classes
determine the coordinate blocks and hence the block shape.

After the two block diagonalizations, the conjugator intertwines two diagonal
matrices. An entry connecting distinct blocks vanishes because the two
eigenvalues at its indices have different valuations. The original conjugator
is therefore block diagonal over the splitting field, and injectivity of the
field embedding gives the same conclusion over the base field.

This gives the conjugacy uniqueness for the ordered contracting regions in
the general linear case of Laurent Clozel, *The fundamental lemma for stable
base change*, Duke Mathematical Journal 61 (1990), §2.1, pp. 259–262.
