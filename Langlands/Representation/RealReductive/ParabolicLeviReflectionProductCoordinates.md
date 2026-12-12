# Common torus coordinates for noncompact imaginary reflections

`ParabolicPair.IsComplexLeviCartanMonomialChart` identifies the complex Levi
centralizer of a real Cartan with a complex torus. It expresses coefficient
conjugation as conjugation of the scalar coordinates followed by the
monomial action of an involutive integer matrix \(S\).

`exists_complexLeviCartanCorootCoordinates_family` chooses a chart once and
expresses each normalized noncompact imaginary coroot as
\(x\mapsto C((x^{a_i(k)})_k)\) with \(Sa_i=-a_i\). The proof uses
the same diagonal coordinates and character lifts for the whole family.
The lift expresses each torus coordinate of a coroot as a product of the
diagonal monomials. Conjugation of the coroot at the real scalar \(2\)
inverts it. Injectivity of the chart and strict monotonicity of the powers
of \(2\) give the identity on the integral exponents.

If the first vectors of the normalized planes have pairwise zero Lie
bracket, their complex half-turns commute by the exponential addition
formula. The half-turns implement the root reflections, so the reflections
commute as endomorphisms of the Cartan. Coefficient conjugation inverts each
half-turn, and its cocycle is the corresponding coroot at \(-1\).
`exists_noncompactReflectionProductDescentCoordinates` then applies
`ParabolicLeviReflectionProductDescent` to give the criterion for every
finite subproduct. A subproduct indexed by \(s\) has a representative in the
full real zero Levi exactly when \(\sum_{i\in s}a_i\) belongs to the difference
lattice \((1-S)X_*(T)\).

The criterion realizes the half-turn and coroot calculation underlying
Shelstad’s real Weyl quotient in *Orbital integrals, endoscopic groups and
L-indistinguishability for real groups* (1983), §3.7, equations (3.7.4)–(3.7.5).
