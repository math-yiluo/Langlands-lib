# Induction of the refined coefficient at each root

`Langlands.Endoscopy.Weighted.Unramified.rootCoefficientInduction` proves
[`RootCoefficientInductionStatement`](RootCoefficientInduction.md). The
comparison of orders gives a sum over **all positive integral multiples**
of a target root. Uniqueness of the triangular expansion then isolates
its **exact restriction** fiber.

## Partition in the subgroup

Write $D_b$ for `D.above b` and $E_a$ for `E.above a`. Fix $a$ and put
$R_a=\{c\mid p(c)\in E_a\}$. A first root in $R_a$ is one with no strict
divisor in $R_a$. Write $F_a$ for their set `D.firstOver E p a`.
Divisibility here requires equal directions and divisibility of the
positive degrees. Both conditions are transitive (`aboveTrans`).

For $c\in R_a$, `firstPartition` chooses a divisor $b$ of $c$ of minimum
degree among those in $R_a$. The finite set of choices contains $c$.
If $d\in R_a$ divides $b$, then $d$ also divides $c$. Minimality gives
$\deg b\leq\deg d$, and divisibility gives the reverse inequality since
$\deg b>0$. Equality of direction and degree gives $d=b$ by `D.inj`.
Thus $b\in F_a$. Any two first divisors of $c$ have its direction, so
injectivity of `D.ray` on $F_a$ makes them equal. Conversely, every
multiple of a first root is retained because $p$ preserves multiples.
This proves the first assertion and gives the disjoint union
$$
 R_a=\bigsqcup_{b\in F_a}D_b.
$$

## Regrouping and recovering the coefficient

For a family $v$ on the source labels, `sumByFirst` computes the sum over
$R_a$ twice. `Finset.sum_biUnion` uses the partition above, while
`Finset.sum_fiberwise_eq_sum_filter` groups by $p$. Thus
$$
 \sum_{b\in F_a}\sum_{c\in D_b}v_c
 =\sum_{x\in E_a}\sum_{p(c)=x}v_c.
$$
Define $T=\mathrm{rootSum}\ p\ (\pi\circ\rho)$. Apply the vector part of
[`rootOrders`](RootOrdersProof.md) to the witnesses of `PoleComparison`
at $a$. The target direction has index type `Unit`, so its fiber contains
all of $F_a$. By the source expansion and the recovery identity of
[`rootRefinement`](RootRefinementProof.md), $Y_b=\sum_{c\in D_b}\rho_c$.
Linearity of $\pi$ and the regrouping above now give
$$
 X_a=\sum_{b\in F_a}\pi(Y_b)
    =\sum_{b\in F_a}\sum_{c\in D_b}\pi(\rho_c)
    =\sum_{x\in E_a}T_x.
$$
Since $a\in E_a$, `Finset.add_sum_erase` separates $T_a$ from this sum.
Moving the remaining terms across gives `E.Expansion X T`. The given
$\sigma$ satisfies the same expansion, so uniqueness in `rootRefinement`
gives $\sigma=T$. In particular, $\sigma_a$ vanishes if no source root
restricts exactly to $a$, even if some restrict to higher multiples.

## Relation to the source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.4(4), p. 193, gives the identity for the induced orbit.
The proof there passes to the subgroup for a root using (3) and subtracts
higher multiples in (5). Here the two expansions encode the subgroup
identities of (2)–(3), pp. 192–193. The common orbit vector hypotheses
supply the comparison of II.1.3(2), whose proof is on p. 191. Applying it
in every subgroup allows triangular uniqueness to perform all the
subtractions at once. The construction of the groups and verification of
the orbit hypotheses lie outside the statement.

The source is `moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
