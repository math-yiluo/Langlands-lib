# Restricting same-Levi products to an analytic curve

The factorization argument of AGIKMS v3, §1.7 and §§2.1–2.3 for Theorem 1.8.1, uses continuation of unnormalized integral identities. Different triples can have different regions of absolute convergence. A line through the tempered point can miss some of those regions. This module gives a compact-picture argument that allows continuation before restriction. It uses no local coefficient formula from §2.6.

`LeviParabolic.AlongCurve` requires the entire finite expansion of `SameLeviFamily.MeromorphicOn` for one entry, with a denominator $d$ nonzero on a punctured neighborhood of zero along the curve $\gamma$. This extra restriction rules out curves contained in the zero locus of the chosen denominator. There is no condition on $d(\gamma(0))$. Composition multiplies denominators and uses a finite sum indexed by the disjoint union of the second expansions.

`AlongCurve.agree` compares two such entries. Fix a flat source section and an algebraic linear functional on the common space of restrictions to $K$. The tested values have entire numerators $n,m$ and denominators $d,e$. On the locus of equality one has

$$de\,(en)=de\,(dm).$$

The extra factor $de$ ensures the identity there even at zeros of either denominator. Continuity extends it to the closure of that locus. If the closure contains a neighborhood, analytic uniqueness on the whole complex normed parameter space gives equality everywhere. Cancel only at regular points of the curve. Separation by the algebraic dual, the target Iwasawa decomposition and flat extensions on the source give equality on all sections, uniformly in a punctured neighborhood for this pair.

`SameLeviFamily.CurveEntries` combines these hypotheses for all ordered pairs. Its `meromorphic` lemma extends a flat section at the center to the full parameter space and identifies the restriction by Iwasawa uniqueness. `of_local` applies the comparison to the diagonal and to each additive split in both directions using `LocalProducts`, as supplied for instance by `ChamberIntegrals.products`. `of_dense` instead uses an ambient dense set carrying the additive and diagonal laws. Both give `AccumulatingProducts` on the curve without requiring a common convergence point on it. Neither lemma assigns a value to a singular entry at the center.
