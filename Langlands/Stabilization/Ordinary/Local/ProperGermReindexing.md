# From target decompositions to the proper Levi fibres

Fix an elliptic Levi datum $i$ in `ComparisonInputs`, its ambient parameters
$j$, and the centre index $n$ of $i$. The finite set indexed by $H$ describes
the strictly intermediate Levis. `ProperGermReindexingStatement` gives a
criterion for `ProperGermFibres` in the individual endoscopic expansion.

Use stable fibres on the target of $i$ with a map $d$ to the parameter space
of the germ centre $D$ satisfying `FibreGermMap`. Write $g$ for the stable
test quotient's Shalika projection over $d^{-1}\{D.c\}$. Work near this set
with support restricted to the inverse image of `equisingularValues`.

`ReindexedProperGerms` asks for a projection $\pi_l$ from the ambient
parameters for each $l\in H$, with the actual ambient indices and all
ambient parameters elliptic. Eventually there are terms $Y(j,l)$ in the
stable target duals such that each proper sum **before** transfer is
$$
 R_j(\delta)=S_{ij}(g\delta)
   +\sum_{l:\,\pi_l(j)\ \mathrm{elliptic}}Y(j,l).
$$
Here $S_{ij}$ is the chosen linear extension of the stable integral.
For each $l$, the transfers of $Y(j,l)$ must satisfy `LiftedGermRow`
with numerator $n$ and lower sum equal to the given intermediate endoscopic
germ on the transfer of $\delta$. In particular this requires actual
bijections of lifts with the upper ambient parameters and identification of
the corresponding terms. It leaves these geometric identifications as data.

The conclusion supplies the projection including the original Levi, the
decomposition of the transferred proper sums, nonzero centre indices for
elliptic projected parameters and the weighted integral evaluations on all
fibres required by `ProperGermFibres`. On the original Levi the lower sum
is the ordinary projection of the transfer of $\delta$.

This is the ordinary regrouping in Mœglin and Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, II.2.6, pp. 268–269, from (3)
to the inner sums of (4), with the diagonal identified by the transfer
identity before (8) on p. 270. It gives the proper terms needed for
Arthur, *A stable trace formula III*, §3, (3.3), p. 30.
