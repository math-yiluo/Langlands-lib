# Spherical letter integrals in rank two

Let $F$ be a finite extension of $\mathbb Q_p$ with residue cardinality $q$.
Normalize Haar measure on $\mathrm{GL}_2(F)$ so that the standard compact
subgroup $K$ has mass one. `splitLetterIntegral` integrates `jointLetterTest` against a
complex function $h$ on the group. The integral is unchanged on conjugating
the argument of $h$ by an element of $K$, by the two invariances of both the
spherical test and the Haar measure.

For right $K$-invariant $h$, `splitLetterIntegral_trace` evaluates the
trace letter as the sum of $h$ at `splitTraceRep`. These are the labelled
upper triangular representatives from `Unramified.MinusculeCosets`.
The proof adapts `Unramified.standardHecke_cornerAction_eq_sum` to a
scalar integral. Existence and uniqueness of a representative modulo
right multiplication by $K$ express the integrand as a finite sum of
constant multiples of measurable coset indicators. Each coset has mass
one. This argument also proves integrability without regularity of $h$.

`sum_splitTraceRep` computes the multiplicities for any summand depending
only on the subset of diagonal slots occupied by the uniformizer. The two
singletons $\{0\}$ and $\{1\}$ have one and zero radical pairs respectively,
so there are $q$ and $1$ choices of labels.

`splitLetterIntegral_det` gives $h$ at `splitDetRep`, the uniformizer scalar
or its inverse according to the involution. Centrality reduces the double
coset to a single translate of $K$. Translating back to $K$ reduces the
integral to a constant times the measure of $K$.
