# Normalizing the product of Weyl quotient measures

This is a measure argument for the two-fold factorization in AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §2.3, with the left quotients and lifts of
§1.7. It uses `WeylProduct` and the comparison theorem for right-invariant
measures in `Langlands.Analysis.Local.QuotientInvariantComparison`.

Write $w=ba z$ for the product of lifts with $z$ central in the first
Levi. The discrepancy normalizes the source radical $N_D$, so conjugating
$aN_Da^{-1}$ by $b$ gives $wN_Dw^{-1}$. Write $X,Y,Z$ for the three left
quotients and $u,v$ for the representative sections of $X,Y$. Assume
the chart
$$
q(x,y)=[b u(x)b^{-1}v(y)]
$$
is defined and measurable. `Lift.kernel` denotes the intersection subgroup
in the corresponding target radical.

For $g$ in the final radical, put $y'=yg$ in $Y$. The element
$$
d=b^{-1}v(y)g v(y')^{-1}b
$$
belongs to the middle radical, by equality of the two classes of
$v(y)g$ and $v(y')$. `WeylProductCoordinates.remainder` is this element.
The same coset calculation on $X$, followed by conjugation by $b$,
gives $q(x,y)g=q(xd,y')$ in $Z$. `map_right_invariant` computes the
volume of a translated preimage by Tonelli. Right invariance in $X$
eliminates $d$ at fixed $y$, then right invariance in $Y$ eliminates
$g$. This proves right invariance of the pushforward of the product of
the two s-finite right-invariant measures. The proof needs no separate
measurability hypothesis on $d$.

`measurePreserving_of_mass` works in a locally compact Hausdorff group
with Borel structures on the final radical, its intersection subgroup
and the final quotient. It assumes regularity of the pushforward and the
specified right-invariant measure on $Z$, and a regular bi-invariant
Haar measure on the intersection. The intersection is closed by continuity
of conjugation. If the two measures agree on one measurable set of
positive finite volume, both are nonzero. Uniqueness up to a positive
scalar on the left quotient and cancellation of this volume give exact
equality. The numerical volume normalization for a particular root
coordinate system remains to be checked in each application.
