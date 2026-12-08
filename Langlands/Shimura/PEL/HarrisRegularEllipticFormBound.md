# Uniform quadratic growth under regular elliptic conjugation

Write \(M(g)\) for the matrix at the distinguished place and \(J=\operatorname{diag}(1,\ldots,1,-1)\). A regular elliptic point of the norm-one group has multiplier one. Indeed `harrisEllipticDiagonalization` expresses the multiplier as the squared modulus of a diagonal entry, and the two possible norm-one multipliers are \(1\) and \(-1\).

`form_ne_zero_of_isRegularSemisimple_of_isElliptic` proves that \(|u^*J M(y)u|\) is positive for any nonzero vector in the closed negative cone when \(y\) is regular elliptic of multiplier one. Diagonalization gives unit entries, and regularity makes them distinct. A positive-multiplier diagonalizing conjugator preserves the cone. The signature-\((1,1)\) pairing lemma applies in rank two regardless of the conjugator's multiplier. The similitude identity transports the conclusion back to \(M(y)\).

For a compact subset \(K\) of the regular elliptic locus, the pairing's modulus has a positive minimum on the product of \(K\) and the unit sphere of the closed negative cone, when this product is nonempty. If \(x\) has multiplier one, the last column \(w\) of \(M(x)\) satisfies \(w^*Jw=-1\), so \(|M(x)_{nn}|\ge 1\). The bottom diagonal entry of \(M(x^{-1}yx)\) is \(-w^*J M(y)w\). Applying the minimum to \(w/\|w\|\) yields the uniform lower bound

\[
|M(x^{-1}yx)_{nn}|\ \ge\ \varepsilon\,|M(x)_{nn}|^2
\qquad (y\in K).
\]

This estimate follows from the distinguished signature and elliptic diagonalization. It supplies the growth of the conjugated matrix height used for regular elliptic integration.
