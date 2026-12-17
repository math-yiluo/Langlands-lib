# The hyperspecial unit under changes of Haar measures and heights

`Langlands.Endoscopy.Weighted.hyperspecialUnit` proves
[`HyperspecialUnitStatement`](HyperspecialUnit.md). The proof is a
specialization of
[`integralNormalization`](IntegralNormalizationProof.md), the proof of
[`IntegralNormalizationStatement`](IntegralNormalization.md), with the test
multiplier $b=a^{-1}$, followed by the bookkeeping of the discriminant
prefactor.

## The two Haar multipliers

Let $H$ be the stabilizer of $x$. It is closed in the locally compact group
$G$, so it is locally compact (`IsClosed.locallyCompactSpace`). Both $G$ and
$H$ therefore satisfy the hypotheses of
[`haar_eq_smul_of_mass`](HyperspecialUnit.md), which compares two regular
Haar measures through their values on a set of original measure one. On $G$
the subgroup $K$ has masses $1$ and $a$, so $dg'=a\,dg$. On $H$ the subgroup
$T$ has masses $1$ and $h$, so $dt'=h\,dt$.

## The quotient measure

The Haar measures `dt` and `dt'` are finite on compact sets and positive on
nonempty open sets, and both are right invariant by hypothesis. With
$dg'=a\,dg$ and $dt'=h\,dt$, the first conclusion of `integralNormalization`
is $\nu'=(a/h)\nu$, the first conclusion of the statement. It does not use any
integrability hypothesis.

## The weighted integral

Fix the weight space data $\mu,\mu',e,c,r$ with $\mu'=c\,e_*\mu$, heights $Y$,
translations $t$ and a set $U\subset L$. Put
$f=$ `orbitFunction G x (unitTest U)`, the pullback of $1_U$ to
$H\backslash G$. Then `orbitFunction_facetUnit` gives

$$
\texttt{orbitFunction G x (facetUnit a U)} = a^{-1} f,
$$

which is the scaled test $f'=b f$ of `integralNormalization` with $b=a^{-1}>0$.
Its second conclusion, applied to the assumed integrability of the product of
the weight for $Y$ and $f$ against $\nu$, gives:

- integrability of the product of the weight for $Y'_i=t+r\,e(Y_i)$ and
  $a^{-1}f$ against $\nu'$, which is the integrability conclusion of the
  statement;
- $\int (\text{weight for } Y')\,a^{-1}f\,d\nu' =
  \texttt{normalizationFactor}\ a\ h\ c\ a^{-1}\ r\ d \cdot
  \int(\text{weight for } Y)\,f\,d\nu$ with $d=\dim_{\mathbb R}V$.

`normalizationFactor_unit` rewrites the multiplier as
$(a/h)\,c\,a^{-1}r^d=(c/h)\,r^d$: the ambient mass cancels against the test
multiplier, while the stabilizer mass remains.

Finally `weightedLieIntegral` is the discriminant factor
$|\det(\operatorname{ad}(x)\mid L/\ker\operatorname{ad}(x))|^{1/2}$ times
`arthurIntegral`. This factor depends only on $x$ and is the same on both
sides, so commuting it past the scalar $(c/h)\,r^d$ (by `ring`) gives

$$
J(\nu',\mu',Y',a^{-1}1_U)=\frac{c}{h}\,r^{\dim V}\,J(\nu,\mu,Y,1_U).
$$
