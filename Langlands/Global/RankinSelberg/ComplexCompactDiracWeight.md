# Concentration of the complex compact Dirac weight

Write \(Q(k)\) for the product of the norms of the trailing principal minors of
a unitary matrix, and \(P(k)\) for the angular polynomial. The weight is
\(|P(k)|Q(k)^{2m}\prod_l |\Delta_l(k)/\Delta_{l+1}(k)|^{s_l}\), where the powers
of the positive ratios are complex powers. On \(Q>0\), every ratio lies
between \(Q\) and \(Q^{-1}\), and \(|P|\leq 1\). These inequalities bound the
weight by \(Q^p\) once \(2m \geq p + \sum_l |\operatorname{Re}s_l|\).
The case \(p=1\) supplies continuity at the zero set of \(Q\).

For a fixed power large enough for continuity, the weight equals \(1\) on
the set \(Q=1\). Compactness gives a cutoff \(a<1\) above which its real
part is at least \(1/2\). Choose \(b\) between \(a\) and \(1\). The open set
\(Q>b\) contains the identity and has positive Haar measure. Multiplying
the initial weight by \(Q^{2d}\) gives a positive contribution bounded
below by \(b^{2d}/2\) on this open set, and the negative contribution is
bounded by \(a^{2d}\). The Lean proof integrates these bounds and uses
geometric decay of \((a/b)^{2d}\) to obtain positive real mass.

This compact concentration argument supplies the nonzero mass for the
trailing-minor weight. Bernstein–Krötz obtain a nonzero seed integral in
opposite-unipotent coordinates for a sufficiently large auxiliary weight in
*Smooth Fréchet globalizations of Harish-Chandra modules*, §12.1.4
(PDF p. 59).
