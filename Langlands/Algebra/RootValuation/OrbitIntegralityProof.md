# Recovering integral components from symmetric values

`Langlands.RootValuation.orbitIntegrality` proves
[`OrbitIntegralityStatement`](OrbitIntegrality.md). This is an algebraic
argument for the finite family of power series in that statement. It uses
row reduction and an elementary symmetric expansion. The finite index set
needs no group structure.

## Passing to the saturation

Write $E_r(b)$ for the sum of products of entries of $b$ over the
$r$-element subsets of the index set $I$. If $X^m b$ belongs to $A$, then

$$
[X^n]E_r(b)=[X^{n+mr}]E_r(X^m b)\in R.
$$

Indeed every product on the right contains exactly $r$ copies of $X^m$.
Thus `IntegralSymmetricValues` holds on the subring $A^{\mathrm{sat}}$
given by `parameterSaturationSubring`. It contains $A$, hence also the
diagonal constants from $R$. The theorem [`rowReduction`](RowReductionProof.md) gives a
matrix $M$ with rows in this saturation and with determinant having unit
constant term.

## Separating the constant terms

For any row of $M$, let $a_j$ be the constant term of entry $j$. The
constant coefficient map is a ring homomorphism, so each $E_r(a)$ lies in
$R$. If $x=a_i$ were outside $R$, it would be nonzero and $t=-x^{-1}$
would belong to $R$ by the valuation ring property. The $i$-th factor
vanishes in the following product. Expanding and grouping subsets by size
gives

$$
0=\prod_{j\in I}(1+t a_j)=1+t\sum_{r=0}^{|I|-1}t^r E_{r+1}(a).
$$

Multiplying by $x$ and using $xt=-1$ gives
$x=\sum_{r=0}^{|I|-1}t^r E_{r+1}(a)$. Every summand lies in $R$, a
contradiction.

The constant matrix $P=M(0)$ therefore has entries in $R$. Its determinant
is the constant term of $\det M$, so $(\det P)^{-1}$ lies in $R$. The
adjugate of $P$ also has entries in $R$, since the inclusion $R\to K$
commutes with adjugates. For each $i$, take the linear combination $e$ of
rows of $M$ with coefficients from row $i$ of
$(\det P)^{-1}\operatorname{adj}(P)$. It belongs to $A^{\mathrm{sat}}$
and $e_j(0)=\delta_{ij}$.

## Extracting a coefficient

For the requested degree $n$, put $N=n+1$ and take
$p=1-(1-e^N)^N$ in the same subring. Since $e_i(0)=1$, the series
$1-e_i^N$ is divisible by $X$, so $1-p_i$ is divisible by $X^N$. For
$j\ne i$, $X^N$ divides $e_j^N$, which divides $p_j$ by the geometric
sum identity. Thus for $b\in A$ we have

$$
[X^n]b_i=[X^n]\sum_{j\in I}p_j b_j=[X^n]E_1(pb)\in R.
$$

This single polynomial in $e$ works in every characteristic and uses only
finite ring operations in the saturation.
