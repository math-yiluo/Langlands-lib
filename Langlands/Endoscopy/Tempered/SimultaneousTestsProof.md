# Proof of simultaneous realization and factorization

`Langlands.Endoscopy.Tempered.simultaneousTests` proves
`SimultaneousTestsStatement`. We use the finite-set presentation of
decomposable tests described in the statement. The argument works for
arbitrary component sets. Only the subsequent use of a sum requires
finiteness of the component set.

## Separate product calculations

Fix $i$. The two localization squares send the classes of the two lifts
to the localization of the same global class (`Localization.common`).
On the operator side, the integrated-coordinate hypothesis with input
$b_k$ identifies entry $jk$ of a local block with
$\lambda_j(R\pi(f)b_k)$ (`Model.entry`). Take the finite index set
$$
I_T=((\{u\}\sqcup S)\sqcup A)\sqcup T.
$$
In Lean the first parenthesis is `Option D.S`, with `none` representing
$u$. For each $v\in I_T$ write $M_v$ for the block on the source test at
$v$, of size $d_v$. The matrix of the tensor operator is indexed by
tuples $k\in\prod_v\operatorname{Fin}(d_v)$, with entry
$\prod_v(M_v)_{k_v l_v}$ at $(k,l)$. Thus
$$
\operatorname{tr}\!\left(\bigotimes_v M_v\right)
 = \sum_k\prod_v (M_v)_{k_vk_v}
 = \prod_v\sum_j (M_v)_{jj}.
$$
The last equality is `Fintype.prod_sum` in `trace_tensor`. It includes
the case of a zero-dimensional block. Splitting the product by the two
disjoint unions and the option type gives the factors at $u$, on $S$,
at infinity and on $T$ in that order.

On the endoscopic side evaluate the stable tensor functional on the
target tuple. By its definition on pure tensors this is the product of
the target distribution values over $I_T$. Splitting this product the
same way gives four groups of stable factors. In both calculations the
product over the subtype of $T$ becomes a product over the finset.
`Family.products` proves these identities with no relation imposed between
the tuples.

## Changes of presentation and transfer

Enlarge the extra set of a test to $T$. At each newly included place the
source is basic and the target is the prescribed partner. In the two
product formulas the corresponding factors equal one by `unitOp` and
`unitStable`, respectively. `Finset.prod_subset` therefore gives equality
with the original values.

If two local transfers match the same source, at each regular index their
stable orbital sums both equal the weighted source orbital sum. Apply
`descends` to obtain equality of the stable values (`Transfer.replace`).
Applying this at every place in $I_T$ proves `Family.replace` at a common
level. For presentations with equal sources use the union of their extra
sets as this level. The operator only uses the source, and the stable
evaluations agree by replacement. This proves `Family.compatible` even
when the exceptional sets and the transfers both change.

## One test for all components

Keep the given source $f,p,t$ and all the specified finite targets
$g_i,q_{vi}$. For each archimedean $v$ and each $i$ choose a transfer
of the **same** $t_v$ by `transferArch`. On $W$ take the basic source
and its partners. The supplied matching, the archimedean choices and
`fundamental` verify `matchAt` on these four parts. This gives a test
with empty extra set and the prescribed projections (`Family.realizes`).

For this one test the two extra products equal one. `compareArch` applied
to each chosen pair identifies the product of stable values at infinity
with `atInfinity i t`. This proves `Family.factors`. The existence
statements `transfer` and `transferAux` are precisely the two parts of
`Family.transfers`. No division or choice of a nonzero test enters either
argument.

## Removing some retained places for a fixed component

For `Family.removable`, fix $i$ and $B\subseteq S$. At each $v\in B$
choose $r_v$ detecting the operator for $i$. Put
$$
c=\prod_{v\in B} O_{vi}(r_v).
$$
Every factor is nonzero, so $c\ne0$. These choices precede all remaining
test data. Given those data, set $p'_v=r_v$ on $B$ and $p'_v=p_v$
elsewhere. Choose transfers of $f$ for every component and overwrite
entry $i$ with the given $g$. Choose transfers $q'_{vj}$ of $p'_v$ for
every $v,j$. Apply `Family.factors` to the resulting simultaneous data.

In the equations for $i$, split the products on $S$ into the complement
of $B$ and $B$. On $B$ the operator product equals $c$ by construction
and the stable product equals $c$ by the assumed local comparisons. On
the complement the source is unchanged, so `Transfer.replace` permits
the use of the prescribed $q_{vi}$ in place of $q'_{vi}$. Reordering the
factors gives the two required equations. For $B=\varnothing$ the common
factor is one. In general it can depend on $i$, which is why this argument
applies separately to each isolated equation.
