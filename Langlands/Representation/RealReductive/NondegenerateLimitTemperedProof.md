# Temperedness of unitary nondegenerate limits of discrete series

The theorem `Langlands.RealReductive.nondegenerateLimitTemperedProof` proves
`NondegenerateLimitTemperedStatement`. Let \(\delta\) be a unitary nondegenerate
limit of discrete series of a linear real reductive group \(H\). Then \(\delta\)
is tempered for every Haar measure on the norm-one subgroup of \(H\).

The proof applies `nondegenerateLimitTemperedReduction` to
`connectedNondegenerateLimitTempered`. The latter theorem supplies temperedness
for each unitary limit with nondegenerate parameter on the identity component
\(H^\circ\). It deduces irreducibility from nondegeneracy and applies the
coefficient estimate for connected irreducible limits.

The reduction uses the finite direct sum in `IsNondegenerateLimit`. On
\(H^\circ\), it writes each \(K\)-finite matrix coefficient as a sum of
coefficients of the constituents, using direct-sum projections on one vector
and orthogonal projections on the other. The connected theorem gives the
\(L^p\) bound for each term for every \(p>2\). Translation by representatives
in the maximal compact subgroup \(K\) preserves \(K\)-finiteness, so the bound
extends over the finitely many cosets covering the norm-one subgroup. If the
sum is empty, the representation space is zero and all coefficients vanish.
