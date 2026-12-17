# Simple reflections in the upper type D chamber

`Langlands.Endoscopy.Real.realEllipticWord` proves `RealEllipticWordStatement`
for every $m$. It supplies the coroot calculation used in the inversion
sequence of `EllipticWord.longest`. The connection to the even orthogonal group
in AGIKMS, Appendix E.1, pp. 195–197 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`), is
through the splitting calculation described in
[RealEllipticWordStatement](RealEllipticWordStatement.md). The proof here
uses just the integral coordinates of `EllipticSpin` and the definitions and
height lemmas of `EllipticWord`.

## Recovering the index

Write $*$ for the final coordinate `none`. The levels of the coordinates in
order are $m,m-1,\ldots,1,0$. Each pair $(i,j)$ satisfies
$\ell(i)>\ell(j)$, where $\ell$ denotes `level`. Conversely `pair_of_levels`
constructs a pair from any such inequality, using the right summand of `Pair`
when $j=*$.

The support of $e_i\pm e_j$ consists of exactly $i$ and $j$. For two equal
coroots, the first coordinate of either must occur in the support of the
other. Comparing the levels in both directions shows that their first
coordinates have equal level and hence coincide. The remaining support
coordinate gives $j$, and its coefficient determines the Boolean sign.
This proves `coroot_injective`.

## Simplicity and height

`Simple` excludes a decomposition into two upper coroots. If the levels
differ by more than one, the ordinary successor $k$ of $i$ exists before $j$,
even when $j=*$. For either sign, `adjacent` uses the decomposition

$$
e_i\pm e_j=(e_i-e_k)+(e_k\pm e_j).
$$

Also, when $j\ne *$, `last_of_simple_sum` splits a sum as

$$
e_i+e_j=(e_i-e_*)+(e_j+e_*).
$$

Thus a simple difference has consecutive indices, and a simple sum has levels
$1,0$. In both cases `height_coroot` gives height one. Conversely `height_pos`
and additivity give height at least two for any sum of two upper coroots.
This proves `simple_iff_height_one`.

## The image of another upper coroot

The additive map `ambient` applies the reflection formula on the entire
integer coordinate lattice so that we can evaluate it on single coordinate
vectors. Its restriction agrees with `reflection` by `reflection_val`.
For a wall supported on $(u,v)$, let $\sigma$ interchange $u$ and $v$.
`ambient_unit` sends $e_x$ to $e_{\sigma(x)}$ with a minus sign precisely
when the wall is a sum and $x$ belongs to the swapped pair.

In `permutes`, a different coroot on the same pair has the opposite choice
of sign. Its pairing with the wall root is zero, so it is fixed. For any
other pair $(i,j)$, `swap_ordered` compares levels after the swap. Since
$\ell(u)=\ell(v)+1$, only $(u,v)$ itself could reverse order. The first
coefficient stays positive by `ambient_head`. Indeed, in the sum case only
the last two coordinates change sign, and the only pair starting at either
of them is the final pair itself. We therefore take the ordered pair
$(\sigma(i),\sigma(j))$ and toggle the sign exactly when $e_j$ acquires a
minus sign. Additivity gives the required coroot equality.

All three arguments start from upper coroot indices. When $m=0$ there are
no such indices, so the proof needs no lower bound on $m$.
