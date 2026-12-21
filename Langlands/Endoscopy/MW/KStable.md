# Stable conjugacy in a real K-space

This is the description in Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.4.4, pp. 81–82 (st1), I.4.6, p. 84
and I.4.7, pp. 85–86, in the coordinates of `KSpace`.

## Geometric centralizer and Galois condition

Write $g\cdot x=gx\theta(g)^{-1}$. The group `stableCentralizer` is
$I_x=G_x Z(G)^\theta$ on geometric points, where $G_x$ is the neutral
component of the stabilizer. `InNeutral` expresses membership by a
connected test scheme over the algebraic closure, a family in the stabilizer
and two sections evaluating to $1$ and $g$. Indeed the image of such a family
is connected and contains $1$. Conversely the neutral component itself is
such a family, using the inclusion and the two points. The center here is
that of the geometric point group. `Subgroup.closure` is algebraic generation,
so adjoining the fixed central elements forms the indicated product.

For $p$ in component $j$ put $a=\widetilde\phi_{i,j}(p)$ and let $u_{ij}$
be the projection of the frame cocycle into $G_i$. The set `Y p i` consists
of $y\in G_i(\overline{\mathbb R})$ with
$$
y\sigma(y)^{-1}u_{ij}(\sigma)^{-1}\in I_a
$$
for all $\sigma$. Then `atConjugator` is $y^{-1}\cdot a$. On the semisimple
locus `Stable p q` says that for such a $y$ one has $a=y\cdot q$ in the
component of $q$. On the strongly regular locus the geometric criterion
in I.4.7 is `Conjugate`, defined in `KSpace`.

## Conclusions

`KStableStatement` asserts equivalence of each relation in the sense of
reflexivity, symmetry and transitivity, and the implication from `Stable` to
`Conjugate`. These algebraic assertions hold on the whole point set. On a
single component `Stable` is precisely `StableInChart` with the uncorrected
Galois difference. Each $y\in Y_i(p)$ gives a unique rational point $p[y]$.
The relation `SameDouble` of belonging to the same
$I_a$–$G_i(\mathbb R)$ double coset is an equivalence, preserves $Y_i(p)$
and gives rationally conjugate values of $p[y]$. Thus the double classes
across the components cover the rational conjugacy classes in the (st1)
class, by the existential condition in `Stable`. The statement includes
neither injectivity of this parametrization nor the other diagrammatic and
topological characterizations of I.4.4.
