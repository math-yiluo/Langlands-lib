# The finite-place image for a simple coordinate

`SimpleFiniteStatement` specializes the graded argument in Arthur,
*The Endoscopic Classification of Representations*, §2.1, Corollary 2.1.2,
(2.1.11), pp. 61–62, to the nonarchimedean geometric transfer in
`Langlands.Endoscopy.SimultaneousTransfer.GeometricTransfer`. The diagram
and its measure lines follow Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.4.11(i) and I.4.12, pp. 95–97.
Trivial symmetry action gives the full stable quotient, the form used for
a simple unitary datum in Mok, *Endoscopic Classification of
Representations of Quasi-Split Unitary Groups*, arXiv:1206.0882v5, §3.1,
Proposition 3.1.1(b), (3.1.9), p. 44. Each embedding uses its own rows.

Assume `SimpleLeviStatement`, `SimpleCoordinateStatement` with the three
slice universes zero, `LeviSemisimpleDescentStatement` and
`LocalRowComparisonStatement`. Over a nonarchimedean local field of
characteristic zero take a local family $Z$, the row laws and a geometric
transfer $C$. For an elliptic coordinate $e$ satisfying `SimpleGeometry`,
the projection of `C.transfer` has range exactly the stable classes fixed
by the top symmetries. This uses the specified geometric and analytic
inputs of $C$ and the regular-point criteria at $e$. It does not establish
these inputs for arbitrary families.

For an auxiliary test $g$, `FixedAuxiliary` means that each symmetry $c$
satisfies $g(q)=w_c(p,q)g(p)$ on all pairs of lifts related by its map
downstairs. Every such test has a matching source Schwartz–Bruhat test
on the entire set of strongly regular matching indices. The source rows
are the finite linear combinations of normalized twisted orbital integrals
in `LocalMatching.rows`. The other side uses the stable orbital sum of the
auxiliary space, with its given central character and measures.

Finally `OrbitalPair.FromLocal` uses a surjective linear coordinate map to
source tests, a map into fixed auxiliary tests and the same linear map on
both sets of orbital evaluations. The latter can restrict regular indices
and change measure coordinates. Such a pair has `Lifts`, the direction of
range inclusion required for the finite factors in `FamilyLifting`.
Surjectivity of the coordinate map concerns the realization of source
tests on the slice. The existence of a source matching a given fixed
auxiliary test is a conclusion.
