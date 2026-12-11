# The finite-place sign of a commutative centralizer

`commutativeLocalCentralizerSign` proves the unit sign for an étale inner form
of a commutative quasi-split centralizer. The sign is Kottwitz's split-rank
sign from *Sign changes in harmonic analysis on reductive groups*, Trans.
Amer. Math. Soc. **278** (1983), pp. 289–290 and 296–297. The local and away
sign interfaces use the difference of the two split ranks.

The proof pulls an adjoint point back to a test on which it lifts along the
fppf quotient by the centre. Its action there is conjugation, which fixes
every point of a commutative group. Equality descends along the cover, so the
inner discrepancies act trivially on every test. The local isomorphisms
therefore agree on overlaps and descend to a group-scheme isomorphism.
Invariance of split rank under this isomorphism gives the unit sign.

The two `sign_eq_one` variants accept commutativity of the inner form by
transporting the group law across the local isomorphism and reflecting
commutativity along the surjective étale cover.
