# The rank-zero residual representation for a split principal series

`Langlands.Endoscopy.SL2` uses the upper Borel $B$ of $\mathrm{SL}_2(F)$
with unipotent radical $N$. Its diagonal torus has the Levi coordinates
of the symplectic group in dimension two. This module identifies the
residual representation in those coordinates.

## Rank zero

Over a field $F$, `SpZero F` is `Matrix.symplecticGroup (Fin 0) F`.
Every element is the identity by extensionality on the empty matrix.
Consequently every subspace of a complex representation of this group
is stable. The order isomorphism between subrepresentations and
subspaces proves `spZero_irreducible_iff`, since simplicity of a vector
space is equivalent to dimension one. This includes representations
with no finiteness hypothesis. The trivial action on $\mathbb C$,
`spZeroUnit F`, is irreducible. By `spZero_unique` every irreducible
is equivalent to it, since any linear equivalence of their carriers
intertwines the actions.

The homomorphism `rankOneLevi` sends
$(a,g)\in F^\times\times\mathrm{Sp}_0(F)$ to
$t_a=\operatorname{diag}(a,a^{-1})\in B$. Matrix multiplication checks
the homomorphism law. Its first diagonal entry recovers $a$ and the
second factor is trivial, so this map is injective.

## The whole Jacquet module as a representation of the Levi

Let $F$ be a nonarchimedean local field. For a representation $\rho$ of
$\mathrm{SL}_2(F)$ write $J=\rho_N$ and let $T$ denote the
[normalized action](SL2NormalizedDerivative.md) on it. For a
quasicharacter $\chi$ and a representation $\pi$ of $\mathrm{Sp}_0(F)$
on $Y$, `IsPureJacquet ρ χ π` means that there is a complex linear
equivalence $e:J\to Y$ satisfying

$$
e(T(t_a)x)=\chi(a)\,\pi(g)e(x)
\qquad(a\in F^\times,\ g\in\mathrm{Sp}_0(F),\ x\in J).
$$

Thus the full normalized Jacquet module affords $\chi\boxtimes\pi$.
This is a stronger condition than specifying the coefficient of $\chi$
in a semisimplification. For nonzero finite-dimensional $Y$,
`isPureJacquet_iff` characterizes it by two conditions. The simultaneous
ordinary $\chi$-weight space must equal $J$ and have dimension $\dim Y$.
Indeed, setting $g=1$ gives the weight condition, and conversely any
linear equivalence of the given dimensions then has the required
equivariance.

`pureJacquet_of_isCompl` takes two nonzero complementary subrepresentations
$V,W$ of $I=\texttt{principalSeries}\ \chi\ 0$. It uses
[`bruhatJacquet`](SL2BruhatJacquetProof.md) and
[`normalizedWeight_of_isCompl`](SL2NormalizedDerivative.md) to verify
these conditions. The residual representation is the product of two
copies of `spZeroUnit F` for $I$ and one copy for each of $V,W$.
This finite product is the direct sum. `IsPureJacquet.not_double`
excludes two copies of **any** irreducible rank-zero representation
in place of one, by comparing dimensions.

## Interpretation

The motivating source is Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
Definition C.2.1 on p. 167 and Remark C.4.6 on pp. 176–177.
The rank-zero model and the full Levi intertwining condition above are
derived here to compute the multiplicity in the split case. In the
notation of the definition, extracting $\chi$ leaves two copies of
$\mathbf1_{\mathrm{Sp}_0}$ on the whole induction and one on each
summand, with divisor $1!$. There is no further $\mathrm{GL}_1$ block
in rank zero. For a nontrivial quadratic $\chi$ the decomposition
hypothesis can be supplied by the complementary irreducible summands
in [QuadraticSplitStatement](SL2QuadraticSplit.md). The identification
of the sole residual irreducible does not imply tempered packet membership
or the parameter assignment for $V$ and $W$.
