# Simultaneous transfer indexed by quadratic Weil subgroups

`Inversion.graph_transfer` proves `NonarchimedeanStatement` for the
inversion twist of $\mathbf G_m$ over a finite extension $F$ of
$\mathbf Q_p$, with the indices in `graphDiagram F dg` given by the
[quadratic Weil graphs](InversionWeil.md). The measure `dg` is any Haar
measure on $F^\times$ in its Borel structure. The source is the quotient
of Schwartz–Bruhat tests on the rational points of the algebraic twist.
The target for each graph uses scalar tests on a point, in the coordinates
of [the torus example](Inversion.md). Neither side has proper Levi terms,
and the automorphism action on each point quotient is trivial.

This is a specialization of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.2.1–2 pp. 28–33, I.2.4–5 pp. 34–35
and I.4.11 pp. 95–96. The calculation uses the explicit toral data
in these coordinates. It does not require an abstract classification of
twisted endoscopic data or the general analytic existence theorem.

## Rows from the inverse pairing

For a graph $H$, `rationalBifactor` pulls the [pair of cycles](InversionPairing.md)
back along the scalar chart. `rationalFactor` is the value of this relative
factor at $(x,1)$. The ratio equation follows from the split calculation,
and the factor is unchanged under rational twisted conjugation since the
square class is unchanged. This is the character law for trivial $\omega$.

In `graphRows` the coefficient of the normalized integral at the chosen
representative $x_a$ of the square class $a$ is

$$ |2|_F^{1/2}\,\Delta_H(x_a,1)\,[G^{x_a}(F):G_{x_a}(F)]^{-1}. $$

The determinant and the index use the algebraic twist and its rational
centralizers. The normalized factor equals the character attached to
$H$ evaluated on $a$. This gives `graphRows_eq` by comparison with the
[rows on rational points](InversionRationalTransfer.md). With the measure
on the full centralizer quotient `graph_row` therefore gives the value

$$ |2|_F^{1/2}\sum_a \Delta_H(x_a,1)\, I_{\rm full}(x_a,f). $$

## Range and uniqueness

The equivalence from Weil graphs to square-class characters makes the
index set finite. A character separating a nonzero square class from
zero gives a second graph distinct from the trivial one. `graphTransform`
reindexes the linear equivalence on the rational source by these graphs.
The equality of rows proves the matching identities. Given arbitrary
complex coordinates, `graph_prescribe` takes their classes on the points,
inverts the equivalence and chooses a single representative of the source
class. The matching identities then give all prescribed values.

Evaluation at the point determines each target class, so matching on
representatives implies uniqueness on the quotient. Injectivity follows
from the equivalence. Both the simultaneous projection and the cuspidal
target are the full product, by the identity actions and the absence of
proper terms. Surjectivity thus proves both image assertions.
