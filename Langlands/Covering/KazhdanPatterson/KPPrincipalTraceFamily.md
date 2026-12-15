# Finiteness from a product comparison

`kpPrincipalTraceFamily` proves `KPPrincipalTraceFamilyStatement`, a local product version of the finiteness argument in Flicker and Kazhdan, *Metaplectic correspondence*, §§22–23. Let $T$ be a finite set of places. Fix a linear irreducible square-integrable representation at each place and a family of tuples of admissible covering representations indexed by $i$. Repeated tuples are allowed. The covering center measures are chosen from the linear center measures as in `kpPrincipalTraceBound`.

Suppose the series over $i$ of the products of the covering traces sums to a fixed complex scalar times the product of the linear traces, on all pairs matching simultaneously for every character with open kernel at every place. In rank $r+1$, write $d_i(m)$ for the product of the dimensions of the fixed spaces at depth $2m$ inside prescribed compact open subgroups on which projection is injective. For all sufficiently large $m$ only finitely many $d_i(m)$ are nonzero, and
$$
\left|\sum_i d_i(m)\right| \le C \prod_{v\in T} q_v^{m(r+1)r}.
$$
If every covering component is irreducible and square-integrable modulo the center for the specified quotient Haar measures, the index type is finite.

The proof takes simultaneous matches of principal indicators at all places. `kpTraceProductGrowth` cancels the positive product of the volumes in the series and applies the local upper bounds to the product of the linear traces. A summable family of natural numbers tends to zero along the cofinite filter, so its support is finite. `kpSquareIntegrableFamilyFinite` combines the resulting growth estimate with the individual eventual lower bounds for square-integrable tuples. The comparison and square integrability of the covering components are hypotheses of the finiteness implication.
