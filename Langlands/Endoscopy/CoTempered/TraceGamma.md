# The trace character comparison
Conjugation invariance on each gamma factor separately by Weil induction.

In the comparison of the maximal and refined integrals, take the character
on $E$ to be $\psi_F\circ\operatorname{Tr}_{E/F}$ and use self-dual measures
on both fields. For the data of `StarFactors`, let $A$ be the GL block and
let $Y$ run through $\phi_{\psi_0}$ and $\phi_{\pi_0}$.
`MainDiagram.TraceGammaStatement` includes the individual identities

$$
\gamma_A(s,\phi_A\otimes Y^\vee,\psi_E) =
\gamma_A(s,{}^c\phi_A\otimes Y,\psi_E).
$$

Here $c$ is trivial over the base field and acts on the Weil variable by
conjugation in the quadratic case. `StarFactors.ResidualDual` requires just
the two residual self-dualities, using conjugate duality in the quadratic
case. The theorem imposes no equivalence between the two residual
infinitesimal parameters. The trace character makes it possible to compare
one factor at a time by induction of the underlying Weil representation.

The result includes the common factorization on a punctured neighborhood
for the graded multipliers of `DiagramNormalizationStatement`. The root
fields and pure grade are supplied for the reflection. Both parabolic lifts
represent its ambient element. The quotient with the maximal mixed factor
in the numerator is exactly `StarFactors.ratio`. The comparison uses the
complex representatives with total division and does not assert a value at
zero. In particular the specialization argument can establish regularity
and nonvanishing of the quotient without a separate formula for its value.

This is a derived form of the comparison in AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Theorem 6.5.1, Steps 3–4, pp. 115–117. The normalizers are those of §1.7.
Proposition A.1.2 on p. 139 compares quotients under a determinant hypothesis.
For the trace character the individual equalities above instead follow
from induction of local constants, conjugation of monodromy factors and
residual duality. No identification of the adjoint grades or proof of
operator regularity is included here.
