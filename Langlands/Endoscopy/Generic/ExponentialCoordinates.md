# Whittaker coordinates from a local exponential chart

`ExponentialCoordinatesStatement` combines `Tempered.ExponentialProductStatement`,
`Tempered.ExponentialFactorStatement` and `Tempered.BracketProductStatement`.
It is a local construction for the paired tests in `TwistedFiltrationStatement`,
motivated by Varma, *On descent and the generic packet conjecture*, §5,
Remarks 5.25–5.26 and Lemma 5.28. The conjugating element and the Whittaker
character can vary independently with the level. This permits an ambient
character fixed across the sequence and a fixed-group character rescaled
at every level.

Let $F$ be a nontrivially normed ultrametric field of characteristic zero.
Take a complete normed $F$-space $E$, an ultrametric Banach $F$-algebra $A$,
a topological group $G$, a continuous linear embedding $i:E\to A$ and an
injective monoid homomorphism $\rho:G\to A$. Let $e$ be a local chart from
$E$ to $G$ at zero, with $\rho(e(y))=\exp(i(y))$ on its source. The
biadditive bracket $b$ on $E$ is carried to the commutator by $i$.
Suppose a continuous linear projection $q$ preserves the compact open
additive subgroup $L$ and kills the additive subgroup $R$.
Fix nonzero $t_n\to0$, a neighborhood $W$ of zero and a compact set $S$.

For every sufficiently large $n$, write $B=t_n L$. Allow subgroups $U,Q$
of $G$, a character $\chi$ of $U$, an element $a$ of $G$ and an additive
character $\alpha$ of $E$ with values in $\mathbb C^\times$. Assume

* $\alpha(b(m,B))=1$ exactly when $m\in B+R$, and $\alpha$ is trivial on
  $t_n^2 W$.
* For $y\in B$, membership of $a e(y) a^{-1}$ in $U$ is equivalent to
  $qy=y$ and membership in $Q$ is equivalent to $qy=0$.
* On the first part $\alpha(y)=\chi(a e(y) a^{-1})^{-1}$. On the second
  part $\alpha(y)=1$.

Then there are an open subgroup $K$ and additive subgroups $M,J$ giving
`Tempered.WhittakerCoordinates` with data $U,\chi,Q,K,a,e,B,M,R,J,b,\alpha$,
with $t_n S\subseteq M$. Thus a chosen compact set of rescaled coordinates
is available for the intertwiner test. No claim about the existence of an
adapted lattice or a choice of the subgroup characters is needed for this
implication.
