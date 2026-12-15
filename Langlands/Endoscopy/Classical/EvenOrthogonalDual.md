# The outer involution on the even orthogonal dual

`Langlands.Endoscopy.EvenOrthogonal.dualStatement` proves
[`DualStatement`](EvenOrthogonalStatement.md) in the [rational coordinate model](EvenOrthogonal.md).
The complex dual is the determinant-one group for the parameter $d=1$.
We first show that conjugation by the reflection $\epsilon$ is outer in
every rank $m+1$. We then determine when the discriminant character gives
this automorphism in the Galois action.

## A determinant test for the centralizer

In the middle plane put $u=x+y$ and $v=x-y$. The linear equivalence
`fromSplit` recovers $(x,y)=((u+v)/2,(u-v)/2)$ and leaves the other
coordinates unchanged. Thus $2(xx'-yy')=uv'+vu'$, so that `pair_split`
writes the entire form as a sum of hyperbolic pairings indexed by `Half m`.

For each pair $k$, `dilation k` scales its first coordinate by $2$ and
its second by $1/2$, fixing the other pairs. These scalars multiply to
one, so this preserves the pairing and has determinant one. Transport
back by `fromSplit` gives `torusElt k` in the dual. For distinct axes
$i,j$ the dilation on the pair containing $i$ has different eigenvalues
on the two axes. Indeed the eigenvalue on $j$ is either $1$ or the
reciprocal of the eigenvalue on $i$. This also works when $m=0$, since
the middle plane alone has two distinct eigenvalues.

If an isometry $A$ in split coordinates commutes with all these dilations,
then for every $k$ the $j$-coordinate of $A e_i$ satisfies

$$ (w_k(i)-w_k(j))(A e_i)_j=0, $$

where $w_k$ denotes the diagonal of the dilation. Separation forces all
off-diagonal entries to vanish. Applying the isometry condition to the
two basis vectors of each pair shows that their diagonal entries multiply
to one. Hence $\det A=1$ (`det_commuting`). Determinant is invariant under
change of basis, so every element of the full group centralizing the dual
has determinant one (`det_centralizer`).

The component action squares to the identity by the homomorphism law.
If the action of $-1$ were conjugation by some $g$ in the dual, then
$g^{-1}\epsilon$ would centralize the dual. But $\epsilon$ negates exactly
the $y$-axis in the original coordinates and therefore has determinant
$-1$. This contradicts the determinant test and proves `dual_outer`.

## Discriminant and standard map

Let $K/F$ be Galois in characteristic zero and $r^2=d$ in $K$, where
$d\in F^\times$. An automorphism fixing $r$ acts trivially by the
definition of `discrSign`. One moving $r$ acts by the outer involution.
In particular $\sigma r=-r$ implies movement because $r\ne 0$ and
$K$ has characteristic zero.

If the whole action is trivial, every automorphism fixes $r$, since the
identity is inner. `InfiniteGalois.mem_range_algebraMap_iff_fixed` then
places $r$ in the image of $F$, and injectivity gives a square root of
$d$ in $F$. Conversely, given a square root in $F$, $r$ equals its image
or the negative of its image. Both are fixed. This argument allows
infinite Galois extensions.

Finally, `standard_det` treats any character $\chi$ with values in
$\mathbb Z^\times$. The standard map sends $(g,\gamma)$ to
$g\,\mathrm{component}(\chi(\gamma))$. The first factor has determinant
one and the second is either the identity or $\epsilon$. The determinant
is therefore $\chi(\gamma)$ viewed in $\mathbb C$, giving the claimed
formula on taking $\chi=\mathrm{discrSign}$.
