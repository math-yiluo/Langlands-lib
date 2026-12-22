# Applying the two vanishing identities at equal levels

`CoefficientFamilies.AdmissibleTraceData` collects the inputs at one set of
places $V=S$ for the argument of J. Arthur, *A stable trace formula III.
Proof of the main theorems*, §2, Proposition 2.2 and §9, pp. 128–131.
The derived lemmas apply `UnipotentVanishingStatement` to the actual three
translated forms for the empty product. They also use
`CoefficientRangeStatement` and `CoefficientRecursionStatement`.

The geometric expansions are evaluated on admissible tests. The coefficient
vectors of the full group in these expansions are the **orbital** ones.
The hypotheses give finiteness of their evaluated supports, the selected
parts of `AdmissibleCoefficientRange` covering the tests, and the descent,
support and translation inputs of `EqualLevelDescent`. On proper Levis the
coefficient comparison is the use of (1.4), together with support on the
orbital indices. The equality of weighted forms is Local Theorem 1′(a).
The other local inputs are vanishing away from the principal datum and
stability at it, from Local Theorem 1′(b). On the spectral side the inputs
are absolute summability and the expansions of the difference and the stable
form by $t$, regrouping at each $t$ by $\nu$ with $\|\operatorname{Im}\nu\|=t$,
and the comparisons (9.1) and (9.2) at each $\nu$. These local and spectral
conclusions enter directly. No additional invocation of (1.2), (1.3) or
(1.5) is made in the specialization. The stable calculation only applies for
quasi-split $G$ on stably null tests.

`endoscopic_sum` and `stable_sum` give (9.3) and (9.4). For the expansion
slot at $V$ the proof uses `C.ellipticOnly`. Its orbital summands agree with
those of `C` on the test by `terms_eq`, so the expansion identities and
support bounds carry over. The all-index differences then follow from the
empty product and elliptic support, by `ellipticOnly_difference` and
`ellipticOnly_residual`. The descent conditions provide both implications
for membership under central translation, agreement away from central
parts, and the formulas on central parts. The finiteness lemmas in
`EqualLevelDescent` control the inner sums. The elliptic and unipotent index
sets and the resulting translated forms are definitionally unchanged.
Thus neither calculation assumes orbital and elliptic coefficients agree
on every semisimple part. Separating different central translates in the
resulting sums is a further step.
