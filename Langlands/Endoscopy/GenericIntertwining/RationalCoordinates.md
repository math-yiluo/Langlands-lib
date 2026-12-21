# Root coordinates for a maximal step on rational points

`RationalWeyl.Coordinates` parametrizes the actual subgroup
$N_\psi\cap a N_{-\chi} a^{-1}$ for a lift from $\chi$ to $\psi$ with
representative $a$. It uses a Borel Haar measure, a surjective map from a
finite product of root spaces carrying the product measure to that Haar
measure, and an equality identifying the inverse image of the level
subgroup with the product of the chosen boxes. Each root space here is a
measured space and may encode several field coordinates.
`Coordinates.Integrates` uses this same Haar measure in `Lift.RadicalIntegral`.

`RationalWeyl.calibrated` treats a maximal step from a signed permutation
$v$ to $\sigma$ adding an inversion $r$. It assumes a `Level` and the
indicated factorizations of cocharacters through its maximal split torus,
distance additivity in the middle frame, and membership of the second
representative $b$ in the level. The three lifts have coordinates for
$\operatorname{Inv}(v)$, $\{r\}$ and $\operatorname{Inv}(\sigma)$,
respectively, over one family of root measures. Smoothness of the inducing
action and the three integral formulas are hypotheses.

`Coordinates.toComplement` obtains the closed complement and the level
factorization from the centralizer comparison and compact subgroup
splitting. Distance additivity puts the first complement in the overlap
and nests the kernels. `LiftProduct.Split.calibrated_of_overlap` uses
$b K b^{-1}=K$ to measure all three patches at the same level. It applies
`calibrated_of_boxes`, using the invariance of the measures transported
from the complements and converting the radical integrals to quotient
integrals. The result gives the product chart for the actual three
measures, hence the operator formula of `LiftProduct.Split.Calibrated.eq_comp`
with the representative correction.

This is a sufficient criterion derived for AGIKMS, arXiv:2410.13504v3,
§1.2 p. 17, §1.7 pp. 23–24 and §2.3 p. 41. Identification of the root
measures with the specified pinned self-dual measures and analytic
continuation are separate issues.
