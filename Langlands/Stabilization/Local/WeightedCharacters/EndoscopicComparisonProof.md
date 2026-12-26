# Proof of the two compact comparisons

`endoscopicComparison` proves `EndoscopicComparisonStatement`, the reindexing
and subtraction steps of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, X.4.3, pp. 1188–1190, and X.4.4, pp. 1191–1193. Both
formulas come from regrouping a single finite sum. The notation $a_s$, $b_{Lt}$,
$d_{Lst}$, $S_{Lt}$, $y_{Lt}$, $z_{Lst}$ and $F_{Lt}$ is that of the page of
`EndoscopicComparison`.

## Coefficients

For an elliptic datum $D$, `iLevi` is the rational number
$|D|^{-1}|E|$ formed from the barred centre orders. `Elliptic.weight_factor`
uses the ellipticity of the first two data and cancels the intermediate order,
which is nonzero by `finiteOrder`:
$|D|^{-1}|F|=(|E|^{-1}|F|)(|D|^{-1}|E|)$. The cast from $\mathbb Q$ to
$\mathbb C$ is multiplicative. With $D=G'(s)$, $E=L'(p_Ls)$ and $F=M'$, this is
the first assertion $a_s=b_{L,p_Ls}\,d_{L,s,p_Ls}$. If the two orders are equal,
`Elliptic.weight_one` gives coefficient one.

## Regrouping

Let $U$ be a set of upper translates on which `Expands` holds. `regroup` writes
$\sum_{s\in U}a_s\,{}^c(SI)^{G'(s)}(f^{G'(s)})$ as
$\sum_{s\in U}\sum_L a_s S_{L,p_Ls}(z_{L,s,p_Ls})$. It then exchanges the two
finite sums and splits the sum over $U$ into the fibres of the projection $p_L$
with `Finset.sum_fiberwise`. In the fibre over $t$ it factors
$a_s=b_{Lt}d_{Lst}$ and uses the linearity of $S_{Lt}$. The result is
$\sum_L\sum_t b_{Lt}S_{Lt}(\text{partialTheta}_U)$. Here `partialTheta` is the sum
defining `thetaE`, restricted to $U$. `compatible_apply` turns `Compatible` into
$S_{Lt}(F_{Lt})=S_{Lt}(y_{Lt})$: the difference $F_{Lt}-y_{Lt}$ lies in the
kernel of the stable projection, hence in the kernel of $S_{Lt}$.

## Inner twist

Let $U$ be the full upper support with $s_0$ removed. `partial_eq` shows that
the fibres over $t\ne p_Ls_0$ do not meet $s_0$. Over these fibres
`partialTheta` is therefore `thetaE`. Fix $L$. Since $s_0=1$, its projection
$p_Ls_0$ is the identity class (`Translates.proj` and `map_one`). The hypothesis
on identity translates then gives equal barred centre orders, and
`Elliptic.weight_one` gives $b_{L,p_Ls_0}=1$. `inner_summand` separates the term
$t=p_Ls_0$ with `Finset.add_sum_erase`. It applies `compatible_apply` to the
other terms and substitutes X.4.3(1) for $S_{L,p_Ls_0}(y_{L,p_Ls_0})$. The
remaining terms combine, by linearity, into $S_{L,p_Ls_0}$ evaluated at `innerTheta`.

`ordinary_sum` uses the fourth assertion of `compactComparison`. It applies this
to $J$ and its ordinary invariant character. The compact invariant character at
the top Levi is then the row `CharacterMaps.comparison`. Since every Levi lies
below the top, its value at $f$ is $\sum_L I^L_M(x_L)$. `endoscopicComparison`
rewrites `innerCompact` with this, regroups the sum over $s\ne s_0$, and
concludes summand by summand with `inner_summand`.

## Endoscopic comparison

Take $U$ to be the full support. `regroup` gives the first formula, since then
`partialTheta` is `thetaE`. For the second, `corrected` subtracts
$\sum_L I^{L,\mathcal E}_{M'}(x_L)$ from the regrouped sum. By
`compatible_apply` the difference vanishes for every $L\ne m$. At $m$ the
support is the single translate $t_0$, with datum $M'$ and hence coefficient
one. Linearity of $S_{m t_0}$ gives the stated difference
$S_{mt_0}(F_{mt_0}-y_{mt_0})$.
