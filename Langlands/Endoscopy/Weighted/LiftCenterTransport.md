# Transport of lift parameters and center indices

This is a change of coordinates for the center quotients and coefficients used in the descent and stable subtraction of Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.4 and 6.3. It works for commutative groups in distinct universes.

`CenterComparison` for \(f:T\to V\) and pairs of subgroups \((G,M)\), \((G',M')\) says that \(f(M)=M'\) and that \(x\in M\) belongs to \(G\) exactly when \(f(x)\in G'\). Thus \(G\cap M=f^{-1}(G')\cap M\). `index` applies the relative index formula for a preimage to identify

\[
 [M:G\cap M]=[M':G'\cap M'].
\]

This includes infinite index, represented by zero. If the first subgroup in each pair lies in the second, surjectivity on \(M'\) and the membership test also give \(f(G)=G'\).

`LiftCoset.Transport` requires the selected parameters to correspond and the comparison to hold on the two fixed centers. It sends the class of \(sx\) to the class of \(f(s)f(x)\). The quotient map exists by the ambient center equality. To prove injectivity, cancel the selected parameter and apply the membership test to \(x^{-1}y\). Surjectivity follows by lifting the Levi coordinate. The resulting equivalence sends the base to the base.

`EndoscopicLifts.CenterTransport` also compares the Levi pair and all induced pairs before restricting to elliptic parameters. Index preservation gives the elliptic equivalence, including preservation of the coefficient and its expression in the inverse convention via `coefficient_invertElliptic`. `row` transports a `TrivialLiftRow` by the same equivalence. It checks the trivial parameter and the two fixed center equalities, preserves the distinguished term and carries all proper indices through the ambient index formula. `refl` realizes the comparison when both placements already use common coordinates.
