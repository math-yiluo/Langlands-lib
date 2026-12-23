# Fixed Weyl terms in a comparison of cell integrals

`KPCellWeylBalanceStatement` isolates the contribution of spectral parameter
zero to the affine balance of two scaled complementary cell integrals.
It is a criterion for the remaining correction to consist of integrals
along unitary lines, in the sense of `LineTrace`.

## Row hypotheses

`KPCellLineRows v c L` represents $L(R,l)$ as a nonzero word scale times
the integral on a cutoff $D(R)$ of the `PeriodCells` diagonal of an
operator $T(l)$ on a finite measure space. The space is second countable
with its Borel measurable structure. Omitted volume tends to zero.
`ScaledLineRows` factors the scaled operators through the multipliers
$\operatorname{word}(l,v_i(t))$ on a countable family of unitary lines,
with the indicated local row product $p$. There is an integrable exterior
term $q$. For all sufficiently large $R$, for almost every $t$ and all $i$,
the integral of $p$ on the cutoff plus the integral of $q$ off it is
$$
  2R a_i(t)+b_i(t)+\pi\,\operatorname{pairedPole}(c_i,d_i,R/\pi,t).
$$
Both crossed numerators satisfy `IsPoleNumerator` and agree at zero.
Only the first one, $c$, is specified as an argument of the predicate.

## Comparison

Take a nonempty set $W$ of outside places, two such expansions $(v,c,F)$
and $(u,d,G)$ with independent data, and a complex scalar $n$. For each
mixed word $l$ suppose $F(R,l)-nG(R,l)$ has an affine asymptotic with
constant $B(l)-T(l)$ as $R$ tends to infinity. Put
$$
 P(l)=\pi\sum_i \operatorname{word}(l,v_i(0))c_i(0)
       -n\pi\sum_j \operatorname{word}(l,u_j(0))d_j(0).
$$
Then $T-(B-P)$ is a `LineTrace`. If $B$ is a `LineTrace` plus a discrete
word expansion `KPDiscreteWordSum` with parameters $z_k$ and weights
$e_k$, the criterion for $T$ itself to be a `LineTrace` is exact. Group
the following three families together by the trace and determinant at
every place in $W$.

| Parameters | Signed weights |
| --- | --- |
| $z_k$ | $e_k$ |
| $v_i(0)$ | $-\pi c_i(0)$ |
| $u_j(0)$ | $n\pi d_j(0)$ |

The weights on each fibre must sum to zero in the sense of `HasSum`.

This formulation comes from `DiagonalExpansion.lineAsymptotic` and the
separation of discrete mixed moments in `KPSignedPacketMomentStatement`.
In the setting of `KPRankTwoRegularCellBalanceStatement`, the two inputs
are the cell integrals multiplied by the common word scale, $B$ is the
stabilized geometric term and $T$ is the normalized discrete discrepancy.
The row expansions and any decomposition of the geometric term are
hypotheses here.
