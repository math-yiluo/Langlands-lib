# Reflection from a paired height estimate

Write $z^*_i=-\overline{z_i}$. For a complex $b$-tuple $s$ and real $R$,
`HasPairedHeightBound s R` requires a single positive $A$ such that
$|f(s)|^2\le A B$ for every finite linear combination $f$ of height
characters and every nonnegative $B$ bounding
$|f(z)|\,|f(z^*\circ e)|$ on $|\operatorname{Re}z_i|\le R$ for all
permutations $e$. This auxiliary condition isolates the estimate suggested
by the two arguments of a Weyl term in a packet inner product.

`HasPairedHeightBound.contractive` applies the estimate to powers of $f$.
If $B<|f(s)|^2$, powers of the ratio tend to zero, contradicting the same
constant $A$ for all powers. Thus the estimate holds with constant one.
For a function satisfying $f(z^*\circ e)=-\overline{f(z)}$ and bounded by
$M$ on the strip, the product for $a+f$ with real $a$ equals
$|a^2-f(z)^2|\le a^2+M^2$. If $\operatorname{Re}f(s)>0$, taking
$a=(M^2+1)/\operatorname{Re}f(s)$ contradicts contractivity.

`HasPairedHeightBound.reflection` applies this observation to the orbit sums
$H_y$ of `Langlands.Analysis.HeightShiftAtom`. Each summand is bounded
by $\exp(\sum_i R|y_i|)$ on the strip. Put
$c=\overline{H_y(s)-\overline{H_{-y}(s)}}$ and take
$f=cH_y-\overline c H_{-y}$. Permutation invariance and reflection give
the required skew symmetry, while $\operatorname{Re}f(s)=|c|^2$.
Thus the orbit sums agree on $s$ and $s^*$ for every $y$.
`exists_perm_of_heightOrbitSum_eq` gives a permutation $e$ satisfying
$s_{e(i)}=-\overline{s_i}$ for every $i$.
