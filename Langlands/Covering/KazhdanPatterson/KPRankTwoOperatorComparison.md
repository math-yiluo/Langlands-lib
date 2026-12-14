# An operator comparison sufficient for the rank-two mixed moments

`KPRankTwoOperatorComparisonStatement` isolates the analytic comparison
needed in one route to `KPRankTwoSelbergMomentsStatement`. This is an
internal sufficient condition. It compares traces before separating local
characters or labeling the individual automorphic summands.

## Data and normalization

Use `KPTraceCoverData` of rank two and twist zero, over a number field with
the given roots of unity of even degree. Use the specified isomorphisms
between the finite completions, continuous in both directions and compatible
with the ground field. The measure on the covering automorphic quotient is
finite, nonzero and right invariant. Fix a cuspidal realization $S$ trivial
on the split centre, spherical at infinity, with irreducible metic components
at all finite places, and fix an attached spectral system.

For all sufficiently large finite sets $V$ containing its exceptional places,
the complement must be tame. At $V$ take arbitrary irreducible admissible
ordinary models of the components of $S$, local splitting data for the
twisted covers and covering Haar measures. The comparison asks for ordinary
Haar measures and two functions $T(\tilde f,l)$ and $U(f,l)$ on tuples of
finite tests and outside words, with the following realizations.

* `KPTraceCoverData.IsGenuineTrace` uses the twisted adelic embeddings and
  the fixed commuting operator in the genuine discrete trace construction.
  The covering word uses `tameLetters` and `tameScale`, in particular removing
  the square root of the local residue cardinality for every first test.
* `IsRankTwoOrdinaryTrace` uses operators $B(f)$ on the canonical ordinary
  quotient with outside spherical image and trace-class compression to the
  full discrete spectrum. The value $U(f,l)$ is the trace of the discrete
  compression of `ordinaryWordOperator` times $B(f)$, in that order. The
  spherical tests use the mass-one corner and integral powers of the last
  Hecke unit. Compression of $B(f)$ to the closure of $S$ must be trace
  class and equal `kpLinearClosureTestProduct` times a common bounded
  operator commuting with the indicated local actions. One such compression
  must have nonzero trace.

For anti-genuine covering tests matching the ordinary tests through
`KPHeckeIntegralIdentity` with the twisted star map at every regular power,
the assertion asks for $T(\tilde f,l)+t_1(l)=U(f,l)+t_2(l)$. Each $t_i$
should satisfy `RankTwoMoments.LineTrace`. Its line family and densities can
depend on the matching pair but are common to all words. Establishing these
realizations and the comparison is part of the assertion.

## Deduction of the spectral moments

`kpRankTwoSelbergMoments_of_operators` assumes this comparison,
`KPRankTwoTamePowerActionStatement` and `KPRankTwoOrdinaryMomentsStatement`.
It bundles the given cocycle and topologies in `KPTraceCoverData`. Distinct
twisted embeddings commute by commutation of the underlying adelic
embeddings. Thus `exists_genuineMoments` chooses genuine discrete subspaces,
outside parameters and bounds before the covering components are supplied.
For each choice of these components it supplies the finite character factors
and the summable expansion.

On the ordinary side the discrete expansion gives fixed auxiliary block
parameters and a distinguished term. The nonzero compression trace and
`exists_kpLinearClosureTestProduct_factor` give a single nonzero coefficient
for the product of ordinary characters. Substituting it into the expansion
for each $B(f)$ puts the identity in the form required by
`KPRankTwoSelbergMoments.of_traces`. That lemma subtracts the auxiliary
coefficients and combines the continuous terms with sign $t_2-t_1$.
