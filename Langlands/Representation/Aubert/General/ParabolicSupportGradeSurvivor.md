# Induction comparison for a parabolic support grade

Let \(P=M\ltimes U\) and \(Q=L\ltimes V\) be actual semidirect
subgroup triples and \(w\) represent the orbit through \(P w^{-1}\).
The comparison takes the target intersection
\(R=L\cap w P w^{-1}\) with a decomposition \(R=M'\ltimes U'\).
The Levi projection from \(Q\) preserves \(Q\cap w P w^{-1}\).
Inverse conjugation takes \(V\cap wPw^{-1}\) and \(U'\) into \(U\)
and gives a continuous group isomorphism \(c:M'\simeq M\).
The modulus hypothesis equates
\(\delta_V(l)\delta_U(c(\operatorname{pr}_{M'}l))\) with
\(\delta_{V\cap wPw^{-1}}(l)^2\delta_{U'}(l)\) on \(R\), using the
Haar scaling characters for conjugation. The topological assumptions
include continuous Levi projections and compact containment for
the radicals as used in the coinvariant comparisons.

`nonempty_orbitPiece_compactInduced_iso` compares the normalized
\(V\)-coinvariants of the Mackey orbit piece with compact induction
from \(R\). It uses the intermediate subgroup
\(\operatorname{pr}_L^{-1}(R)\) of \(Q\) and applies
`Induction.Coefficient.splitStagesCoveredCompactEquiv` along the
Levi retraction. The stabilizer radical acts trivially on the
covariance, so its coefficient coinvariants identify with the
original coefficient space. The surviving coefficient action is
transported along \(c\circ\operatorname{pr}_{M'}\).
The split-stage Haar ratio is
\(\delta_V/\delta_{V\cap wPw^{-1}}\), and the modulus identity
combines it with the original half-modulus twists to give
\(\delta_{U'}^{1/2}\).

Compactness of \(R\backslash L\) gives the compact-to-smooth
induction isomorphism. With the support orbit comparison, using
compactness of \(P\backslash G\), this proves
`nonempty_jacquetSupportFiltration_graded_normalizedInduction_iso`.
It identifies the actual grade at the inducing object with
normalized induction from \(R\) of the pullback along \(c\).
These deductions implement the surviving orbit calculation in
Bernstein–Zelevinsky §§5.1–5.2 using split-stage induction and
coinvariants.
