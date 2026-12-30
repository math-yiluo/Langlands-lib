# The opposite splitting and the rational Kostant section

`Langlands.Endoscopy.Tempered.OppositeKostantStatement` identifies the two
sums in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Appendix D.5, p. 190, immediately before (‡). The use of the principal
cocharacter to realize the first sum on a rational slice is an internal
reduction. The statement applies in particular to the simply connected
cover used for the splitting invariant.

Let $K$ be a separable closure of the characteristic zero field $F$. Start
with a rational splitting $d$ with positive simple vectors $X_j$. There
are positive integral coefficients $c_j$ of the principal cocharacter in
the simple coroots. Replacing the raising vectors by $c_j X_j$ gives a
rational splitting $Q$. Its distinguished lowering vector descends to
$Y_0$ over $F$. For **every** family $y_j$ of opposite root vectors with
$[X_j,y_j]=H_j$ the simple coroot tangent, the extension of $Y_0$ equals
$\sum_j y_j$. Such a family exists.

For a bilinear form satisfying $\beta([h,x],y)=\beta(h,[x,y])$, take $Y$
in the sum of the negative simple root spaces with $\beta(X_j,Y)=1$ for
all $j$. One can use the same family for the two expansions
$$
 (Y_0)_K=\sum_j y_j,\qquad
 Y=\sum_j \beta(X_j,y_j)^{-1}y_j,\qquad \beta(X_j,y_j)\ne 0.
$$
The assertion about $Y$ is conditional on these hypotheses. Rational
conjugacy of the two sums after projection requires a further argument.
