# Regrouping induced orbit sections

Let $P\subset Q$ be closed subgroups of a locally compact, Hausdorff,
$\sigma$-compact nonarchimedean group $G$ with $P\backslash G$ compact. Fix
$w\in G$ and suppose the stabilizer $H=Q\cap wPw^{-1}$ of $Pw^{-1}$ in $Q$
is contained in $P$. Thus $H$ is also its stabilizer in $P$. Let $X$ be a
smooth complex representation of $P$.

For each $J=P,Q$ take a pair of invariant open sets in $P\backslash G$ with
difference $Pw^{-1}J$. Write $U_J$ for `upper`, the $J$-representation on
vectors of smooth induction from $X$ supported in the larger open set.
`match_orbit` proves that given $f\in\operatorname{Ind}_P^G U_P$ there is
$F\in\operatorname{Ind}_Q^G U_Q$ such that
$$
 F(g)(w^{-1}p)=f(g)(w^{-1}p)\quad(g\in G,\ p\in P).
$$
These are smooth inductions with their given coefficient actions.

## Restriction and regrouping

The orbit restriction on each $U_J$ is a surjective intertwiner to `piece`,
the compact induction from $H$ to $J$ of the action through $h\mapsto w^{-1}hw$.
In [CorrectedGradedReduction](../../Representation/Aubert/General/CorrectedGradedReduction.md),
`CorrectedFiltration.orbitRestriction` composes the quotient projection with
`OpenOrbitSupportPair.smoothQuotientIso`. The lemmas `orbitRestriction_surjective`
and `orbitRestriction_eval` give surjectivity and identify the composite with
restriction to $w^{-1}J$.

For $a$ induced from the $P$ orbit piece, `regroup` constructs the section
induced from the $Q$ orbit piece given by
$$
 b(g)(q)=a(qg)(1).
$$
The hypothesis $H\subset P$ gives covariance in the inner variable. A uniform
open right stabilizer of $a$ works for $b$, and its conjugate intersected with
$Q$ works for $b(g)$. Associativity gives covariance in the outer variable.
In particular `regroup_eval` gives $b(g)(p)=a(g)(p)$.

For compactness, choose a compact $C\subset Q$ with $PC=Q$ by intersecting
compact representatives for $P\backslash G$ with $Q$. For fixed $g$, local
constancy gives only finitely many values $y=a(cg)$ for $c\in C$. Each such
$y$ admits compact representatives $D_y\subset P$ for its support modulo $H$.
Writing $q=pc$ gives $b(g)(q)=y(p)$, so the support modulo $H$ is contained
in the image of the finite union of $D_y C$. It is closed there by smoothness.

Finally apply `regroup` to the restriction of $f$ and lift $b$ by
`smoothInductionSurjectivity` through the restriction from $U_Q$. The two
evaluation formulas give the required equality.
