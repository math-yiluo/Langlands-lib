# Changing the base of the fibre product

`LeviFiberComparisonStatement` gives the comparison and character
calculation at the end of Kaletha, *On L-embeddings and double covers of
tori over local fields*, Amer. J. Math. **148** (2026), Remark 6.4.6,
pp. 1284–1285. The change of base uses Fact 5.1.2(1), p. 1258, and the
relative lift of Lemma 6.4.2, p. 1283 (`kaletha-tori-double-covers-2026`,
SHA-256 `7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).

Write $S\to M\to T$ for the morphisms $j,a$ and $b$ for their continuous
composite on points. In the application $S$ is a maximal torus and
$T=M_{\rm ab}$. Use the following four `CoverDatum` objects, each
assumed to satisfy `IsDoubleCover`. A tilde denotes its double cover
and $p$ the projection with the corresponding subscript.

| Datum | Base | Indices in the application |
|---|---|---|
| $U$ | $S$ | $R(S,M)$ |
| $C$ | $S$ | $R(S,G)\setminus R(S,M)$ |
| $V$ | $S$ | $R(S,G)$ |
| $D$ | $T$ | $R(M_{\rm ab},G)$ |

Assume a continuous homomorphism $g:\widetilde C\to\widetilde D$ over
$b$ preserving the signs. Assume also the continuous open quotient
homomorphism $m:X\to\widetilde V$ over $S(F)$ from the Baer construction,
acting on signs by multiplication. Here the two products in the statement are

$$
X=\widetilde U\times_{S(F)}\widetilde C,\qquad
Y=\widetilde U\times_{T(F)}\widetilde D
$$

with $b p_U$ on the left in $Y$. No identification of root sets is needed
once these maps are supplied.

The assertion gives a topological group isomorphism
$e:X\to Y$, $(x,y)\mapsto(x,g(y))$. Its second coordinate is also the
abelianized coordinate of `D.leviLift` on $y$. Indeed Fact 5.1.2(1)
identifies $\widetilde C$ with the pullback of $\widetilde D$ over $S(F)$.
The first projection of $Y$ is an open quotient as a base change of
$p_D$. Composing it with $p_U$ makes $Y$ a topological extension by
$\mu_2^2$, with the coordinatewise inclusion $i$. Transporting $m$
along $e$ yields an open quotient $n:Y\to\widetilde V$ over $S(F)$.
The map on signs sends $(z,w)$ to $zw$, so exactness gives
$\ker n=\{i(z,z):z\in\mu_2\}$.

Pullback by $n$ identifies genuine continuous characters of $\widetilde V$
with continuous characters of $Y$ restricting on $i(z,w)$ to $zw$ in
$\mathbb C^\times$. In particular each separate negative sign acts by
$-1$. For every genuine character $\chi$ of $\widetilde D$ the statement
also gives a unique equivalence $d_\chi$ to the genuine characters of
$\widetilde U$ satisfying

$$
\theta(n(x,y))=(d_\chi\theta)(x)\chi(y).
$$

Dividing by $\chi(y)$ kills the kernel of the first projection, so the
quotient descends continuously to $\widetilde U$. Conversely multiplying
by $\chi(y)$ gives a character trivial on the diagonal and therefore one
on $\widetilde V$. This is the input to `LeviPairsStatement` for the
fixed torus. It requires no surjectivity of $M(F)\to T(F)$.
