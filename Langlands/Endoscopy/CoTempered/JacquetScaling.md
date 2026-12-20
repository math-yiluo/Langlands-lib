# Absorbing the Weil epsilon factor in a segment expansion

`JacquetGamma.scale r P` multiplies a factor $P(c,l;s)$ by $r(s)^l$. Here $c$ is the doubled center and $l$ the Deligne length. This is an auxiliary normalization for the products in `JacquetGamma.Expansion`, derived from `Parameter.normalizedGamma_factor` and the segment lengths in AGIKMS §§7.4–7.5.

For `StarFactors` $X$, `epsilon X` is the underlying Weil epsilon value for the denominator, evaluated using the character and measure of $X$. It is a unit at every argument. `Infinitesimal X` asks for an intertwiner of the infinitesimal parameters of the associated Arthur parameter and the ordinary parameter of the inducing member. Tensoring it with the identity on the conjugated GL parameter identifies the two underlying Weil classes. Consequently `num_eq` and `den_eq` factor the numerator and denominator as the same epsilon value times their respective monodromy factors. Only `num_eq` needs the intertwining hypothesis.

Given two data $X,Y$ and a positive integer $N$, `exists_scale` gives a function $r$ with nonzero values satisfying

$$\epsilon_X(s)=\epsilon_Y(s)r(s)^N.$$

Algebraic closedness gives each root separately. The assertion gives no analyticity or continuity of $r$. In a block comparison the intended $N$ is the excess of the sum of lengths over the changed Weil line. This lets one distribute the difference of the epsilon factors across the changed segments. The resulting weighted factors are auxiliary functions in the product identities.

`string_scale` and `pair_scale` give the powers $l$ and $2l$ for the string and the opposite-center pair. In particular `segment_scale` cancels exactly the same power from both sides of the string-to-segment quotient. `regular_scale` transports nonvanishing on a punctured neighborhood. These facts use only the pointwise nonvanishing of $r$ and include the empty string at length zero.

The normalization is an internal algebraic construction for the modified gamma comparisons in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §§7.4–7.5, pp. 129–132. The choice of roots is independent of the argument in the paper.
