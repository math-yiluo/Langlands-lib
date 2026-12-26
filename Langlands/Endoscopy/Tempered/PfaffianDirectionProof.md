# From the skew trace gradient to the orthogonal Lie algebra

`Langlands.Endoscopy.Tempered.pfaffianDirection` proves
`PfaffianDirectionStatement`. Apply `pfaffianGradient` and denote its skew
gradient by $H$. Put $Z(X)=H(BX)B$. This is continuous and homogeneous of
degree $m$ under nonzero scalars. Since $B$ is symmetric and $H$ is skew,
$Z(X)^tB=-BZ(X)$. For $Y$ skew for $B$, the matrix $BY$ is skew. The
strict chain rule for $X\mapsto BX$ gives the derivative in direction $Y$
as $\operatorname{tr}(H(BX)BY)=\operatorname{tr}(Z(X)Y)$.

For an isometry $g$ with inverse $h$, one has $g^t B=Bh$ and
$g^t(BgXh)g=BX$. When $\det g=1$, the transformation laws of the paired
sum and its gradient give $P(gXh)=P(X)$ and
$H(BgXh)=gH(BX)g^t$. Multiply the latter on the right by $B$ to obtain
equivariance of $Z$.

For $X$ skew for $B$, apply `pfaffianAdjugate` to $BX$. The first product
identity gives $Z(X)X=P(X)I/2$. The second yields $BXZ(X)=P(X)B/2$.
Cancelling $B$ proves commutation. Under the two power hypotheses,
`nilpotentPowers` gives $\operatorname{rank}(BX)=\operatorname{rank}(X)\ge 2m$,
so $H(BX)$ and hence $Z(X)$ are nonzero. The independence criterion in
`nilpotentPowers` now applies to $Z(X)$ and the odd powers.
