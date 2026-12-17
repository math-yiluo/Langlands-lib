# Normalizing a product of two radical measures

In the induction step of AGIKMS, arXiv:2410.13504v3, §§1.8 and 2.3,
one needs to compare integration in the full Jacquet cell with successive
integration in a Levi and in the outer cell. `RadicalProduct X Y Z` gives
the group calculation for such a comparison, independently of the choice
of Weyl representatives. It requires homomorphisms $i:X\to Z$ and
$j:Y\to Z$ such that $e(x,y)=i(x)j(y)$ is a homeomorphism and $i(X)$
normalizes $j(Y)$. Conjugation can be included in $i$.

The function $b_y(u)$ is the second coordinate of $j(y)i(u)$. The normalizer
condition implies $j(y)i(u)=i(u)j(b_y(u))$. Consequently left multiplication
by $e(x,y)$ acts on coordinates by

$$
(u,v)\longmapsto (xu,b_y(u)v).
$$

`map_isHaarMeasure` proves invariance of the product measure under this map
by the measure-preserving skew product theorem. Finiteness on compact sets
and positivity on open sets are transported by the homeomorphism. Thus the
pushforward is a Haar measure. In the locally compact second-countable
case `measurePreserving` uses Haar uniqueness and cancels the mass of one
measurable set of finite nonzero mass to fix the scalar. Its volume comparison
is an explicit hypothesis. In particular, it can use a product of compact
open sets with prescribed volumes.

For an integrable $F$ on $Z$ with $F(e(x,y))=f(x,y)\chi(y)$, suppose the
inner integral of $f$ is $H(y)$. Given the measure-preserving chart,
`integral_outer` applies Fubini to $F\circ e$ and pulls $\chi(y)$ out of
the inner integral. This proves integrability of $H\chi$ and identifies its
integral with that of $F$. The argument works for complex scalar factors
without any character hypothesis.
