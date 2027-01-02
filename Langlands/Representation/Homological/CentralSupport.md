# The central shift for regular Ext

For a topological group $G$ with abstract centre $Z$, the support
condition `modCenter G` allows all subsets of $KZ$ with $K$ compact.
Write $D_{G/Z}$ for the associated [supported dual](SupportedDual.md) on
smooth representations of $G$. The notation refers only to the support
condition. The representations need not factor through $G/Z$.

Suppose $G$ is Hausdorff, locally compact, totally disconnected and
$\sigma$-compact. Suppose there are $r$ locally constant additive
coordinates $h_i:G\to\mathbb Z$ and central elements $z_i$ such that

* $h_i(z_i)>0$ and $h_j(z_i)=0$ for $j\ne i$,
* the common kernel of the $h_i$ in $Z$ is compact.

These are the data of `CentralCoordinates` for a finite index set of
cardinality $r$. On finite-length representations,
`CentralCoordinates.regularExt_shift` proves vanishing of smooth regular
Ext in degrees $n<r$ and existence of natural isomorphisms
$$
\operatorname{Ext}^{r+q}_{\mathrm{reg}}\simeq R^qD_{G/Z},\qquad q\ge 0.
$$
Both sides are derived using the full smooth category and then restricted
to the opposite of its finite-length subcategory. The statement concerns
existence and makes no assertion of independence of the order of the
coordinates.

## Support and coordinates

`bounded J` requires containment in some $KZ$ and finiteness of the
image under each coordinate in $J$. The empty set of indices gives
`modCenter G`. Bounding every coordinate gives exactly containment in a
compact set. Indeed, each coordinate has finite image on compact sets.
Conversely if $s\subseteq KZ$ and every $h_i(s)$ is finite, then the
central factors in expressions $x=kz$ with $x\in s$, $k\in K$ lie over
the finite product of the sets $h_i(s)-h_i(K)$. Each nonempty fibre on
$Z$ is a translate of the compact common kernel, so the union of the
relevant fibres is compact. Multiplying it by $K$ gives the required
compact set.

## Releasing a bound

For $i\notin J$, impose a lower bound on $h_i$ or on $-h_i$ in addition
to `bounded J`. These are the two `side` conditions with signs $1,-1$.
The cut $h_i\ge 0$ is invariant on both sides by the open kernel of
$h_i$ and gives a [support cover](SupportedDualCover.md). The intersection
of the two conditions is `bounded (insert i J)` since integer intervals
are finite. Each side satisfies the [ray hypotheses](SupportedDualRay.md)
for $z_i$ or $z_i^{-1}$, respectively. Positive powers preserve the lower
bound in the signed coordinate, compactness modulo $Z$ and all the
other bounds in $J$. Negative powers eventually violate the signed bound.

Finite-set induction now applies [the one-degree shift](SupportedDualShift.md)
for each insertion. Degree zero vanishes at every insertion, and in positive
degrees the connecting isomorphism reduces the degree by one, yielding
both claims by induction. Finally `regularExtIso` applies right derivation
to the evaluation isomorphism `compactIso` and its inverse. This identifies
the starting functor of the iteration with smooth regular Ext.
