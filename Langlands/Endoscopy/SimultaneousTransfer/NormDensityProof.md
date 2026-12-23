# Dense interior of the strong norm locus

`normDensity` proves [`NormDensityStatement`](NormDensity.md). Let $F$ be
a nonarchimedean local field of characteristic zero. Take a connected
reductive source $G$ with twist $\alpha$ of finite geometric outer order,
a quasi-split target $H$ with geometrically inner twist $\theta$, and
[norm data](GeometricNorm.md) $N$. We prove that the interior of
`N.strongLocus` is dense in $H(F)$ for the local topology. Membership
requires a strongly regular source witness over $K=\overline F$.
The witness need not be defined over $F$.

## Varying the twisted element in the pinned torus

Work in the geometric chart of $N$ over $K$. Write $T$ for its pinned
source torus and $e$ for its source origin. By
[`NormChart.bad_constructible`](NormFixed.md) there is a constructible
subset $C$ of $T$ whose $K$-points are the parameters $s$ for which the
twisted adjoint action at $se$ fixes some $g\in G(K)$ outside $T(K)$.

Let $\nu$ be the sum of the positive coroots. For each $t\in T(K)$,
[`NormChart.generic_centralizer`](NormCocharacter.md) puts the full fixed
subgroup at $\nu(z)te$ inside the torus for all but finitely many
$z\in K^\times$. Evaluating this inclusion on $K$-points shows that
$\nu(z)t$ avoids $C$ for all such $z$. To apply this result to the twist
over $K$, `geometric_order` transports the given inner power over $K$ to
the chosen algebraic closure of $K$. Base change preserves iterated
composition by induction and carries conjugation to conjugation by the
base-changed point.

## From cofinite sets of scalars to an open of the torus

The finite set of exceptional scalars may depend on $t$.
In `open_of_translates`, take any nonempty Zariski open $V$ in $T$ and
choose $t\in V(K)$. The inverse image of $V$ under $z\mapsto\nu(z)t$
is open in $\mathbb G_m$ and contains $1$. The lemma `choose_scalar`
finds a $K$-point in this inverse image outside the exceptional set.
Indeed, the exceptional scalars give a finite union of closed points.
Its complement is nonempty since $K^\times$ is infinite and distinct
$K$-points have distinct images. By irreducibility this complement meets
the inverse image in a nonempty open, which has a $K$-point since $K$
is algebraically closed.

Thus every such $V$ meets $T\setminus C$. This dense constructible set
in the Noetherian torus contains a nonempty open $U$ by
`ClosedOrbit.exists_isOpen_subset_of_dense`. For every $s\in U(K)$
all fixed $K$-points at $se$ lie in $T(K)$. In `regular_torus`,
[`NormChart.regular_of_fixed`](NormFixed.md) turns this condition into a
regular model at $se$, proving `NormChart.RegularTorus`.

## Return to the local field

Quasi-splitness supplies connected reductivity of $H$. We now apply
[`NormData.dense_of_regularTorus`](NormOpen.md). The torus norm map,
conjugation and translation by the target origin give a nonempty
geometric open with witnesses from $U$. Its projection to $H$ is open,
and every $F$-point there belongs to `N.strongLocus` because the fibre
over an $F$-point has only one underlying point. The preimage in $H(F)$
is analytically open and dense by local Zariski density. It lies in the
interior of `N.strongLocus`, which proves the claim.
