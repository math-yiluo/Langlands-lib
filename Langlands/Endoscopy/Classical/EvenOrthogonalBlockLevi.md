# The even orthogonal Levi with residual binary plane

`Langlands.Endoscopy.EvenOrthogonal.blockLevi` proves
[`BlockLeviStatement`](EvenOrthogonalParabolicStatement.md) for any field
$F$ of characteristic zero and $d\in F^\times$. Let $l$ be the last common
cut, with $l=0$ for the empty set of cuts. Suppose the flag has no wing or
$l=m$. Write $q=m-l$ and $D=\prod_b\mathrm{GL}_{b-s_b}(F)$, where $s_b$
is the largest cut strictly below $b$, or zero if there is none. The two
isomorphisms of groups of field points are

$$D\times\mathrm{SO}_{2(q+1)}^d(F)\simeq M^\circ,\qquad
  D\times\mathrm O_{2(q+1)}^d(F)\simeq M.$$

Both act on every vector by [`Cuts.blockAction`](EvenOrthogonalParabolic.md).
The determinant is that of the last factor. With identity GL blocks, the
reflection in that factor maps to the ambient $\epsilon$.

The convention for adjoining the pair normalizer comes from Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §§1.1–1.2,
pp. 16–17. The antidiagonal pairing and middle swap are in §A.3,
pp. 140–141 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The proof derives the products directly from the rational coordinates of
[EvenOrthogonal](EvenOrthogonal.md). Only the algebraic formulas are needed
from the local-field setting.

## Coordinates and the forward map

`Slots` indexes pairs $(b,i)$ with $0\le i<b-s_b$. Their positions $s_b+i$
are distinct since an earlier endpoint is at most the start of any later
interval. To locate a position $j<l$, take the least cut strictly above
$j$. This accounts for every position before $l$. The remaining positions
are exactly $l+i$ for $0\le i<q$.

Collect the left and right coordinates on these slots as $u$ and $v$.
Restriction along `Cuts.shift` gives $z$ on the other $q$ hyperbolic pairs
and the binary plane. Reindexing the sum in the pairing gives

$$ B_m((u,v,z),(u',v',z'))=u\cdot v'+v\cdot u'+B_q(z,z'). $$

`block_formula` evaluates the pairings in `pairedAction` against the dual
axes. The slot positions are all below $m$, so only the hyperbolic branches
of the axis formulas occur. For $A=\operatorname{diag}_b(A_b)$ and residual
isometry $h$, the action is therefore

$$ (u,v,z)\longmapsto (Au,(A^{-1})^t v,hz). $$

The two dot products are unchanged. Composition gives the product action,
and taking the inverses of all factors gives the inverse linear map.
Reading off the left and residual submatrices recovers every parameter,
proving injectivity. `act_det` reindexes rows and columns simultaneously
in the order $u,v,z$ and applies the block triangular determinant formula
twice. The factors $\det A$ and $\det(A^{-1})^t$ cancel. Since `shift`
keeps the two binary coordinates, the reflection that negates the second
one extends to exactly the same reflection on the whole space.

## Recovering the factors from the flags

Let $C$ be the subgroup of the full orthogonal group preserving both sets
of common flag spaces. Each such space is the span on one side of all slots
whose endpoint is at most the chosen cut (`layer_eq`). The formula above
preserves them all.

Conversely take $g\in C$. A column for a slot with endpoint $b$ is supported
on that same side at endpoints at most $b$, by applying $g$ to the flag
space at $b$. This holds for $g^{-1}$ as well. If $i,j$ index axes on the
same side and $i^*,j^*$ are their paired axes, then

$$ g_{ij}=B_m(g e_j,e_{i^*})=B_m(e_j,g^{-1}e_{i^*})=(g^{-1})_{j^*i^*}. $$

Applying the column bound to the last entry excludes all strictly earlier
endpoints too. If $i$ is a slot axis and $e_j$ is a residual basis vector,
then $g_{ij}=B_m(e_j,g^{-1}e_{i^*})$ vanishes by orthogonality to the
opposite flag space. Thus there are no
entries between distinct blocks, between sides, or between either side
and the residual space.

`small_inv` reads off the left blocks of $g^{-1}g$ to obtain inverses for
the individual left blocks. The displayed entry identity gives their
inverse transposes on the right. `rest_isometry` inserts arbitrary residual
vectors with both slot vectors zero and applies preservation of $B_m$.
The residual matrices of $g$ and $g^{-1}$ are inverse, so the restriction
is a full isometry of $B_q$. These three restrictions reconstruct $g$ on
all coordinates (`recover`).

## Passing to the stated Levi groups

By the [standard flag theorem](EvenOrthogonalStandardFlagProof.md), a wing
at $l=m$ can be erased in $M^\circ$.
Consequently $M^\circ=C\cap\mathrm{SO}$ in both cases. The same flag
comparison shows that conjugation by $\epsilon$ preserves $P^\circ$.
The torus $T^\circ$ lies in $M^\circ\subseteq P^\circ$, so the two-component
formula for $T$ in the [pair normalizer theorem](EvenOrthogonalPairNormalizer.md)
implies stability under $T$.
Thus the extended Levi is the join of $M^\circ$ and $T$. Both are contained
in $C$ since $\epsilon\in C$. Every determinant-minus-one element of $C$
is $k\epsilon$ with $k\in\mathrm{SO}$ by the
[determinant decomposition](EvenOrthogonalComponentProof.md). Cancelling
$\epsilon$ gives $k\in C$, proving that the join is all of $C$.

The full action now gives the second isomorphism. Restricting the residual
factor to determinant one gives the first by determinant cancellation.
When $q=0$, the entire binary plane remains in the residual space, whether
split or anisotropic. When there are no cuts, $D$ is the empty product and
the residual group has the original dimension.
