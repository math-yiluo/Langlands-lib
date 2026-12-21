# The two lifts of the quadratic action in the elliptic datum for SL₂

Let $E/F$ be a quadratic extension in characteristic zero, $K$ a separable
closure of $F$, and $\tau:E\to K$ an $F$-embedding. Write $T$ for the
kernel of the norm on $\operatorname{Res}_{E/F}\mathbf G_m$. The dual torus
in the elliptic datum for $\mathrm{SL}_2$ is the complex torus
$\widehat T=\operatorname{Hom}(X_*(T_K),\mathbf C^\times)$. The element
$s$ is its nonidentity Galois-fixed point.

The source is T. Kaletha, *Lectures on the Stable Trace Formula with
Emphasis on SL₂*, Examples 3.14 and 3.37, pp. 65 and 74
(`singapore-endoscopy-beyond-2024`, PDF pp. 78 and 87). The second
example specifies the exchange matrix in $\mathrm{PGL}_2$ for the
nontrivial Galois element. The formulas below translate that choice into
the adjoint coordinates of [SL2EllipticTorus](SL2EllipticTorus.md).
The Lean declarations are in `Langlands.Endoscopy.Data.SL2EllipticTorus`.

## Evaluation and the dual action

In the [cocharacter description of the norm kernel](../LocalDuality/QuadraticKappa.md),
the two embedding coordinates have sum zero. The coordinate $c_\tau$
at $\tau$ gives an isomorphism with $\mathbf Z$. Let $y_\tau$ be its
inverse image of $1$. `dualCoordinate` is the multiplicative equivalence
$z\mapsto z(y_\tau)$ from $\widehat T$ to $\mathbf C^\times$. Its
inverse takes $t$ to $y\mapsto t^{c_\tau(y)}$. The inverse identities
follow from $y=c_\tau(y)y_\tau$ and $c_\tau(y_\tau)=1$.

`dualEmbedding` sends $z$ to
$d(z(y_\tau))$, where $d(t)=\operatorname{diag}(t,1,t^{-1})$.
The upper left entry recovers $z(y_\tau)$, so the embedding is
injective. Its image is `torusGroup`, equal to the dual subgroup of
`datum` by `dualEmbedding_range_datum`. On `quadraticKappa` it gives
$d(-1)=$ `sElt`. Replacing $\tau$ by the other embedding negates
$y_\tau$, hence inverts the coordinate. `dualEmbedding_change` expresses
this as conjugation by `weyl`.

For a group $W$ and $q:W\to\operatorname{Gal}(K/F)$,
`latticeDualAction` acts by
$(wz)(y)=z(q(w)^{-1}y)$. Let $W_E$ be a subgroup of index two and
assume $w\in W_E$ exactly when $q(w)\circ\tau=\tau$. The formula for
the Galois action on cocharacters in `quadraticCoordinate_action`
shows that $q(w)^{-1}$ sends $y_\tau$ to itself for $w\in W_E$
and to its negative otherwise. Thus `dualEmbedding_action` intertwines
this action with conjugation by $n(w)=$ `weylHom WE hWE w`.

## Two group isomorphisms over $W$

`normOneLMap` takes $(z,w)$ in $\widehat T\rtimes W$ to
$(d(z(y_\tau))n(w),w)$. Equivariance proves multiplicativity.
The second coordinate recovers $w$, and cancellation of $n(w)$
then recovers $z$. The image consists precisely of the pairs $(g,w)$
for which $gn(w)^{-1}$ lies in `torusGroup`. This is `endoscopicGroup`.
For $W$ a topological group with $W_E$ open, `normOneLEquiv` gives the
resulting group isomorphism onto the group of `datum WE hWE hopen`.

In the basis $(e,h,2f)$ of $\mathfrak{sl}_2$, exchanging the two
standard basis vectors of $\mathbf C^2$ interchanges $e$ and $f$
and negates $h$. The adjoint matrix is

$$
P=\begin{pmatrix}0&0&2\\0&-1&0\\1/2&0&0\end{pmatrix}.
$$

`kalethaSwap_val` verifies this matrix for `kalethaSwap`, defined as
$d(-2)n$ with $n=$ `weyl`. Since $n$ inverts the torus,
$d(c)nd(c)^{-1}=d(c^2)n$. Choosing $c^2=-2$ gives $P$.
`kalethaLEquiv` is `normOneLEquiv` conjugated by $(d(c),1)$
in the endoscopic extension. Its formula `kalethaLEquiv_apply` is
independent of the square root. The first coordinate is $d(z(y_\tau))$
on $W_E$ and $d(z(y_\tau))P$ on its other coset. Both isomorphisms
send `quadraticKappa` over $1$ to the element $(s,1)$ of the datum.

These are group isomorphisms. The topology enters the construction of
the matrix datum through the openness of $W_E$. This module does not
assert a homeomorphism or calculate an orbital integral or transfer factor.
