# Root factors for a twisted Levi

`LeviRootFactorsStatement` states the cocycle and cochain calculations
used in the two triangles of Kaletha, *On L-embeddings and double covers
of tori over local fields*, Amer. J. Math. **148** (2026). The main
references are the proof of Proposition 6.3.1 on p. 1282 and the proof
of Lemma 6.4.3 on pp. 1283–1284. The input comes from Lemma 6.1.1,
Fact 6.1.7 and Lemma 6.2.1, pp. 1277–1281, and the comparisons in
§§5.3–5.5, pp. 1264–1268 and 1274, especially (5.5.1). The source is
`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.
This module states a derived result and contains no proof.

## Gauges and Tits factors

Work over a locally compact nontrivially normed field $F$, with a finite
Galois normed extension $K$ splitting $S$. Let $M\to G$ be a twisted Levi
inclusion, $S\to M$ maximal in both groups, and $a:M\to T=M_{\rm ab}$
the quotient by the derived subgroup. Use the actual signed partition
$A\sqcup C\simeq D$ of $R(S,G)$ into $R(S,M)$ and its complement, and
any `IsLeviOrbitReduction` $\pi:C\to Q$ of the complement onto the
Weyl orbits for $M$. The labels on $T$ pull back to the integral orbit
sums. Write $f$ for the cocharacter map of $S\to T$ and
$F^*=\mathrm{analyticPull}(f):\widehat T\to\widehat S$ for its dual.

Take reduced split pairings for the two inclusions with compatible
bases, meaning that each simple root for $M$ is simple for $G$. For
the resulting base gauges $p,d$ there is a unique orbit gauge $c$ whose
pullback and $p$ form $d$. Indeed, positivity agrees on internal roots
and is constant on each complementary orbit. For all Tits systems the
full cocycle is the product

$$t_D(d)=t_A(p)\,F^*t_Q(c).$$

For any other compatible triple $p',c',d'$ the gauge change from $d$ to
$d'$ likewise equals the internal gauge change times the pullback of the
orbit gauge change. These follow by partitioning the signed products
and grouping the complementary terms by fibres of $\pi$. The second
triple need only respect the partition.

## Cochains

For any continuous χ-data $\alpha,\beta$ on $A,Q$, respectively, one
can choose continuous χ-data on $D$ by combining $\alpha$ with norm
inflation of $\beta$ along $\pi$. The function $\chi$ on characters of
$S_K$ used here is extended by the constant character $1$ off $D$.
Write $r_A,r_C,r_D$ for the cochains of these restrictions in gauges
$p,\pi^*c,d$, and $t=F^*r_Q$ for the pulled cochain of $\beta$ in $c$.
For any continuous surjection $q:W\to\mathrm{Gal}(K/F)$ of topological
groups use a common Artin family for $C,Q,D$ satisfying the stabilizer
norm law. For any choices on $Q,C$ there is $z\in\widehat S$ with

$$t(w)=z\,r_C(w)\,q(w)(z^{-1}).$$

For any choices on $A,D$ there is $y\in\widehat S$ with

$$r_A(w)\,t(w)=y\,r_D(w)\,q(w)(y^{-1}).$$

Each equality holds for all $w$ with one comparison element. The first
uses the signed reduction with its fibre sums. For the second, partition
the product for the full cochain and allow a coboundary for the choice
of representatives. Multiplying its comparison element by $z$ gives
$y$. This calculation precedes the use of the relative pinned Tits lifts
in the embedding formulas.
