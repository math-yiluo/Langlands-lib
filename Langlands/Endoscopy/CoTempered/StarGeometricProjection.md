# Projecting the geometric series at the inducing rank

`StarGeometricProjectionStatement` derives `D.ProjectedCount ρ d` from a description of the simple factors before projection. This is a step in passing from the structure formula in AGIKMS (arXiv 2410.13504v3, Theorem C.1.1 and Remark C.1.2, pp. 166–167) to the cuspidal derivative of Definition C.2.1 (p. 167). The role of the non-conjugate-self-dual hypothesis in that argument is illustrated by Lemma C.2.2 (p. 168).

Let $Y$ be the segment model `D.seg ρ d` and $R$ the reflected general linear factor. The table satisfies `D.Tower`. Both $Y$ and $R$ are irreducible and $R$ is inequivalent to $Y$. The statement leaves the construction and identification of $R$ to the application. In particular, it does not presume inequivalence at a self-dual twist.

## The input series

`ListsFactors X F` means that $X$ has a composition series with grades equivalent to the family $F$, indexed up to a bijection. Every occurrence has its own index. Write $J$ for normalized Jacquet restriction at the inducing rank, and $\rtimes$ for normalized induction from the specified Levi. Each tensor below is pulled back in the coordinates of that Levi.

For each residual class $τ$, `D.GeometricSeries ρ d R` supplies an upper Levi with radical a limit of compact subgroups and with $Y\rtimes τ$ admissible. The lower data list the factors of $Jτ$ as $Z_j\boxtimes q_j$ with irreducible $Z_j$, and the factors of $Y\rtimes q_j$ as $a_{jk}$. If there is no lower Levi the index set for $j$ is empty. The factors of $J(Y\rtimes τ)$ are then prescribed as

$$
 Y\boxtimes τ,\qquad R\boxtimes θ,\qquad
 Z_j\boxtimes a_{jk}\quad (j,k).
$$

The reflected residual label $θ$ is unrestricted. The series description is a hypothesis. Establishing it from a geometric lemma for the groups in question, with any required modifications for even special orthogonal groups, is separate.

## The result

For a residual target $σ$, let $f$ be the table column counting $Y\boxtimes q$ in $Jτ$. Let $w(q)$ count $σ$ in $Y\rtimes q$ for $q$ in the support of $f$. The multiplicity of $Y\boxtimes σ$ in $J(Y\rtimes τ)$ is

$$
 \sum_q f(q) w(q) + [τ=σ].
$$

This gives the input `ProjectedCount` for the commutation argument in `StarTableCommutation`.
