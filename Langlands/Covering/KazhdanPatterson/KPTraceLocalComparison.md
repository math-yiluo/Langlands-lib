# Localizing the trace comparison at a finite place

`KPTraceLocalComparisonStatement` gives a conditional form of the passage to one place in Flicker and Kazhdan, *Metaplectic correspondence*, §20. Assume `KPTraceComparisonStatement` and fix adelic cover data in rank $r'+1$ with $r'>0$. Take the cuspidal realization and local linear components required by that comparison, including the split-centre, spherical, unramified and central character hypotheses. Use the canonical comparison between the two completion models. Choose local splittings and Haar measures on the linear groups, covers and centres.

A `KPComparisonPair` consists of matching Schwartz–Bruhat functions together with the local restrictions at the auxiliary places. The first auxiliary place requires supercusp forms. At both auxiliary places the nonelliptic orbital integrals must vanish. At the second auxiliary place the functions must also vanish on the singular set.

Suppose there is a tuple of such pairs at the places of $V$ for which every linear trace is nonzero. For any $w$ in $V$ distinct from both auxiliary places, there are genuine irreducible admissible unitarizable local representations $\widetilde\tau_i$ and complex weights $m_i$, at least one nonzero, such that for every pair of functions matching through their central averages at $w$,

$$\operatorname{tr}\tau_w(f)=\sum_i m_i\operatorname{tr}\widetilde\tau_i(\widetilde f).$$

The family on the right is summable. The conclusion allows infinitely many terms and does not assert positivity or integrality of the weights.

The proof `kpTraceLocalComparison` uses `kpTraceCoverMeasure` for the invariant quotient measure. The canonical completion isomorphism respects the global embeddings, and `KPTraceCoverData.isHomeomorph_twisted` verifies the topologies of the chosen splittings. Apply the assumed comparison and use `kpTraceIsotypic` on its local constituents to get their positive invariant forms and the coefficient action. Apply `kpTraceSlice` to the product traces on the spaces of pairs. Each weight is the product of the other local cover traces multiplied by the global constant and divided by the product of the other linear traces. The original test at $w$ witnesses nonvanishing. At $w$ the auxiliary conditions are vacuous, so the identity applies to all matching pairs there.
