# Separating compact translates by a dense cell

Let $G$ be a nonarchimedean topological group, $U,P$ subgroups and
$B\subseteq P$. The hypotheses of `CartanCell U P B` are that $UP$ is
dense, $(U\cap W)P$ is a neighbourhood of one for every neighbourhood
$W$ of one, and conjugations by $B$ are equicontinuous at one on $U$.
The intended example is the cell given by a unipotent radical and the
opposite parabolic, with $B$ in a dominant chamber of the Levi.

Suppose $a$ varies along a filter on $G$, eventually lies in $B$ and
satisfies $aua^{-1}\to 1$ for each $u\in U$. Consider equalities
$$
 x b = a y,\qquad b\in B,\quad x\in X,\quad y\in Y
$$
for fixed compact sets $X,Y$. All the eventual assertions below are
uniform in these choices.

## Approaching the parabolic

`eventually_left_mem` proves that $x$ eventually lies in $KP$ for every
open subgroup $K$. Choose an open subgroup $V$ with $xVx^{-1}\subseteq K$
for all $x\in X$, using compactness. For each $y$, one can choose $v\in U$
so close to one that $bvb^{-1}\in V$ for all $b\in B$ and still have
$yv=up$ in $UP$. Indeed, $y(U\cap W)P$ is a neighbourhood of $y$ for
any neighbourhood $W$ of one and meets the dense cell.

For $y'$ close to $y$, the slice condition gives $y'v=uwqp$ with $q\in P$
and $w\in U$ small enough that $awa^{-1}\in K$ whenever $a\in B$.
Eventually $aua^{-1}\in K$ as well, so $a y'v\in KP$. Induction by compactness
on the set $Y$ in `IsCompact.induction_on` combines these neighbourhoods
into one eventual bound. Now $x b v b^{-1}$ lies in $Kx$ by construction
and in $KP$ by the given equality and $b\in P$. This proves the assertion.

## Detecting a region by conjugation

Assume $P$ closed. Fix $u\in G$ and a compact $D$ disjoint from $P$.
`eventually_avoid` proves that $d=bub^{-1}$ eventually cannot belong to
$D$. Choose an open subgroup $K$ with $KP$ disjoint from $D$ by compactness,
then an open subgroup $W$ with $x^{-1}Wx\subseteq K$ for all $x\in X$.
If $d\in D$, apply the first assertion to the original equality and to
$(xd)b=a(yu)$ with compact bounds $XD$ and $Yu$. They give $x=wp$ and
$xd=w'p'$ in $WP$. It follows that
$$
 d=(x^{-1}w'w^{-1}x)(p^{-1}p')\in KP,
$$
a contradiction. Thus if $bub^{-1}$ stays in such a $D$ on $B\setminus S$,
then eventually $b\in S$. This is `eventually_detect`, a criterion for
transferring depth conditions across compact translates.
