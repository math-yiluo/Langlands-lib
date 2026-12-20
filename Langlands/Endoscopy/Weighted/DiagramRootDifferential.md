# The norm differential and the centralizer root

Consider an indivisible restricted root of a diagram, with orbit length
$d$ and norm character $\chi$ on the quotient torus. Let $n$ be the
period in `DiagramTorusQuotient`. Applying the twist to a coroot acts on
its index by the corresponding permutation. Since the coroot map is
injective, the period on cocharacters gives a period on every root
index. Thus $d\mid n$.

The root test of Waldspurger, *Endoscopie tordue*, pp. 27 and 36, uses
$+1$ for the indivisible restriction and $-1$ for its double. Write
$z=\chi(\epsilon)$. For an active factor the integer `scale` is

$$
  m=\begin{cases}d&z=1,\\d/2&z=-1.\end{cases}
$$

In the second case `active_iff` gives a multipliable root. The period
condition on `DiagramRootOrbit` gives even $d$. The definition extends
to all factors by using $d/2$ when $z=-1$ and $d$ is even, and $d$
otherwise. In all cases $m$ is positive and divides $n$. Its image
`scaleUnit` in a field of characteristic zero has norm one for an
ultrametric norm with $\lVert p\rVert<1$ and a prime $p\nmid n$.

`DiagramRootChart.lieValue` divides the differential of $\chi$ by $m$
in the root field. Suppose the connected centralizer has the indicated
root set and the character coordinates of the torus Lie element $X$
are the projection of the fixed toral point $Z$. For an active factor
`lieValue_root` proves that the image of `lieValue` in the splitting
field is $\beta(Z)$ for a root $\beta$ of the connected centralizer.
Indeed `active_root` gives $\beta=\alpha_{\rm res}$ for the positive
sign and $\beta=2\alpha_{\rm res}$ for the negative sign. In either
case the integral pairing identity is

$$
   \chi(\pi g(y))=d\alpha_{\rm res}(y)=m\beta(y).
$$

`differential_eq` extends this formula by tensor induction. Division
by $m$ gives the result. In the coordinates of the splitting of
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3,
`lieValue_split` uses `IsDiagramSplitting` to supply the projected
point. The same root works for every final central coordinate since
roots vanish on the central lattice and hence also on its scalar
extension. These assertions identify the evaluations for active
factors without asserting a converse parametrization of the roots.
