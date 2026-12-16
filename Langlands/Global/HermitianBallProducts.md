# Matching first variations of the two frame products

For a translation $t$, section $f$ and stabilizer family $k$, let
\[
 R(v,y)= k(v)^{-1}(t f(y))^{-1}.
\]
This is `frameBallProduct`. In these coordinates the inverse action on a
vector fixed by $k$ evaluates to the action of $tf(y)$ on that vector.

`frameBallEntries` observes six entries of the three columns of $t^{-1}g^{-1}$.
Writing $m_{ij}$ for the $i$-th coordinate of the image of the $j$-th unit
vector, their order is $(m_{11},m_{13},m_{23},m_{32},m_{22},m_{12})$.
For $g=R(v,y)$ the observed isometry is $f(y)k(v)$. The evaluation product
rule and the derivatives in `HermitianBallSections` give the observed
variation for the null product in direction $((r,p,s),(z,b,x))$ as
\[
 ((l(r),p,w(s)),w(z),b,x).
\]
Here $l$ is the line derivative and $w$ is the skew parametrization. For the
unit section with plane stabilizer the derivative is obtained by interchanging
$(r,p)$ and $(z,b)$. This `frameBallPermutation` preserves the maximum norm.

Assume $l,w$ are injective, the line family satisfies `IsFrameLineVariation`,
and the null product maps the neighborhood filter at zero onto the neighborhood
filter at its center. The observed derivative is injective by the formula.
`frameBallProduct_charts` applies `exists_common_ballCharts` to get open
charts for both products and a common observation satisfying `HasChartNorm`.
