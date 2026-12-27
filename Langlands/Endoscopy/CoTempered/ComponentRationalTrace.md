# Twisted comparison on a rational chart

This is an internal argument for the single-piece case of AGIKMS,
Appendix B, Proposition B.3.2(2a). It compares the extension of the
terminal object in §§B.4–B.5 with the induction direction in Theorem
B.2.3(5). The center correction comes from the two exponents in
AGIKMS (arXiv:2410.13504v3), §4.4, pp. 88–89. The sign of the
assigned dual uses the ordinary split rank of the supporting Levi,
while each term of the outer sum uses the fixed split rank of its
Levi. Example 4.4.1 illustrates the difference for the split orthogonal
plane.

`ComponentEuler.FixedWeyl.Rational.Geometry` requires a rational chart
matching the ambient terminal family, a stable split torus and a stable
subset $J$ of retained roots. For some section of the Weyl quotient,
conjugation by the shift of [ComponentRationalBruhat](ComponentRationalBruhat.md)
must carry the standard parabolic at $J$ onto the opposite inducing
parabolic in chart coordinates and send its radical into the kernel of
the inducing projection.

Write $p$ for `cut (system R) J`, the complement of the associated
subset. The standard chart has a splitting and is opposed to the source
chart. The Levi roots identify equivariantly with the associated subset
and the charts satisfy `Nested`. The Levi radicals are limits of compact
subgroups.

Take Haar measures $\mu$ and $\nu$ on the ambient and Levi identity
subgroups, respectively. `LabelTerms` requires $\nu$ to be the restriction
of the full Levi Haar measure. The [transfer of tests](ComponentTransfer.md)
also requires $\nu$ to be right invariant.

For a Levi label of degree $d$ we use `LabelTerms` with total
and fixed ranks increased by $|p|$ and the number of orbits in $p$,
respectively. The ambient input realizes opposite induction and has
`ExactTerminal` in degree $|p|+d$. The representation $\tau$ realizes
its full terminal object and $\rho$ realizes standard induction of the
assigned Levi dual. The comparison on the identity component is given
by an equivalence between the restrictions of $\tau$ and $\rho$.

Under these hypotheses `Rational.trace` proves equality of the twisted
distributions for $\tau$ and $\rho$ up to the ambient center correction
at the outside involution $\epsilon$. `Matches.faceTopology` supplies the
ambient topology, and opposition gives positivity of the opposite
character. Thus [exists_cover](ComponentRationalCover.md) gives the
Weyl action, diagram and ordered cells needed by
[trace_of_cover](ComponentFixedCells.md).

If both restrictions are irreducible, `Rational.outside` gives
$$
c(\tau(\epsilon)x)=(-1)^{Z.\mathrm{total}-Z.\mathrm{fixed}}
                       \rho(\epsilon)c(x)
$$
for **every** linear map $c$ intertwining the restrictions. This follows
from [outside_of_trace](ComponentTrace.md) and the evaluation of
`CenterRanks.correction` in [ComponentRanks](ComponentRanks.md).
The trace comparison itself allows reducible restrictions.
