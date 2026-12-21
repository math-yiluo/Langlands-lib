# Regular rank in the even orthogonal Lie algebra

Let $F$ have characteristic zero, let $m\geq 0$ and let $d\in F^\times$.
Use the symmetric form `EvenOrthogonal.gram m d` in dimension $2m+2$.
For every nilpotent $X$ skew with respect to this form,
`EvenRegularRankStatement` asserts that $X^{2m+1}=0$ and that
$$
\operatorname{rank}_F(Y\mapsto XY-YX)=2m(m+1)\quad\Longleftrightarrow\quad X^{2m}\ne 0.
$$
Here $Y$ ranges over the skew Lie algebra and the target is the full matrix
space. In dimension two the right hand side uses $X^0=1$.

This auxiliary calculation identifies the nilpotents with regular
homogeneity exponent for the even orthogonal orbital analysis in AGIKMS
D.1.2 and D.3. It concerns the rank over the ground field and leaves the
classification of rational orbits separate.
