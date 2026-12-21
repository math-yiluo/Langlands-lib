# Finite trace comparison on an assigned orthogonal family

`HasIntegralSectorComparison` keeps the central character and the original
summands in the finite trace identity. Let $V$ be the selected finite set,
$\mathcal B$ an ambient family of subspaces, and $\Omega$ the prescribed
character of the full centre. There are an injection $X:J\to\mathcal B$,
a function $m:J\to\mathbb N$ and a nonzero common scalar $z$. Each $X_j$
is genuine discrete, has central action $\Omega$ and lifts outside $V$.
There are irreducible admissible models $\pi_{j,v}$ occurring isotypically
in $X_j$ for $v\in V$. For every tuple of `KPComparisonPair` at the
selected places with the specified auxiliary flags,

$$
\prod_{v\in V} \operatorname{tr}\tau_v(f_v)
 = \sum_{j\in J,\; k\in\operatorname{Fin}(m_j)}
 z\prod_{v\in V}\operatorname{tr}\pi_{j,v}(\widetilde f_v).
$$

The sum converges over finite subsets of the indicated dependent sum. Each
subspace occurs once among the $X_j$. Only the summation repeats it. The
multiplicities can vanish and the scalar need not be one. The condition
does not assert that every weak lift contributes.

`integralSectorComparison` proves this for any orthogonal family of
irreducible subspaces spanning the discrete part. It assumes matched
source powers, compatible central characters, the local and outside data
of `TraceComponents` and the spherical comparison, the indicated Haar
measures and compatible topologies, and a finite nonzero right invariant
automorphic measure. In particular the source has integral fixed vectors
and the degree is a unit outside $V$. The auxiliary places in $V$ are
distinct.

The argument adapts `comparison_of_transfer` and
`MatchedPowers.comparison`. Choose the projected Haar measure and apply
`exists_placeTensor` to the given characters. Choose the matched powers
with these local central measures. The cutoffs, corrected places, selected
scales and two weight formulas give the inputs to `MatchedPowers.finiteSum`.
Use the prescribed family in that theorem. The corrected fibre is a
succession of subtypes, so forgetting the predicates embeds it in
$\mathcal B$. The final subtype predicate is exactly `HasKPCentralAction`.
`lift_on_fiber` gives the outside condition. `comparison_of_isotypic`
provides the local models and passes from elliptically supported tuples
to all the indicated comparison pairs. Multiplying the convergent series
by the common scalar gives the stated `HasSum` identity.
