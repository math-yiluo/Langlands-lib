# Pairwise compatibility of the maps to the relative group

`Langlands.Stabilization.Descent.DescentArrowsStatement` gives the local
complex calculation and the reduction from adelic to local comparisons in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.7.7(2), pp. 887–888. The three pairs use the maps of VII.7.6,
pp. 881–882, and VII.6.6, p. 848. MW write out the first pair. The
other two follow by keeping track of passage to the central quotient.

## Local complexes

`DescentSquare` uses multiplicative groups with a Galois action in the
convention of `TwistedElliptic.CoeffComplex`. The degree $-2$ group is
trivial. The intended identifications over an algebraic closure are

| Field | Group | Complex in degrees $-1,0$ |
|---|---|---|
| `U` | $I_\star$ | $\bar S_{\rm sc}\to S^\theta$ |
| `V` | $I_\star/Z(G)^\theta$ | $\bar S_{\rm sc}\to S^\theta/Z(G)^\theta$ |
| `X` | $G$ | $S_{\rm sc}\to S$ |
| `Y` | $G_\sharp$ | $S_{\rm sc}\to S/Z(G)^\theta$ |

The square has horizontal arrows `proj` and `sharp` to the central
quotients and vertical arrows `inc` and `incSharp`. It commutes in both
degrees. `proj.c` is surjective on geometric points. This assumption does
not concern rational points or cohomology. The image of `inc.c` is fixed
by $\theta$. The equivariant map $n:Y^0\to T$ has an injective comparison
$\iota:T\hookrightarrow X^0$ satisfying
$$
\iota(n(\mathrm{sharp}^0(x)))=x/\theta(x).
$$
Here $T$ models $(1-\theta)S$.

`first` places $V^{-1}$ in degree $-1$ alone. `target` is
$Y^{-1}\to T$ with differential $n\circ d_Y$. The two left arrows to
`first` discard degree zero and use `proj.b` or the identity in degree
$-1$. The three arrows `q1`, `q2`, `q3` to `target` use respectively
`incSharp.b`, `sharp.b`, and the identity in degree $-1$, and the trivial
map, $n\circ\mathrm{sharp}^0$, and $n$ in degree zero.

`Commutes` asserts equality of the induced maps on continuous degree-zero
hypercohomology for all three pairs. For $U$ the routes go through `first`
and $X$. For $V$ they go through `first` and $Y$. For $X$ compare the
direct arrow with the composite through $Y$.

## Adelic comparison

For a family of these squares take the restricted product of the target
hypercohomology groups relative to prescribed subgroups $K_v$. Supply its
homomorphism `reduce` to $Q$. The three `Via` hypotheses require each
pair of global evaluations to come from two elements of this restricted
product. At each place both entries must be obtained from a common local
class by following the indicated paths. The conclusion is
`DescentDiagram.Compatible`, the condition for descent in
`DescentProjectionStatement`.

Identifying the complexes and the abelianization maps of the local groups,
constructing the pairwise adelic inputs, and verifying these restricted
product factorizations are arithmetic inputs to this result.
