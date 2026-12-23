# Unordered coordinates on a symmetric orbit

For the enlargement used in the comparison of Mœglin–Waldspurger
I.6.3(13), choose one positive embedding from each pair in a symmetric
orbit. Write $\tau$ for the involution on the root field and $s$ for
the positive section of the [quotient sequence](OrbitSequences.md).
For $t$ in the norm-one subgroup, `RootOrbitUnits.quotient_defect`
computes the defect at a positive embedding $i$ as

$$
 \left(\frac{\sigma s(t)}{s(\sigma t)}\right)_i=
 \begin{cases}1 & \sigma^{-1}i\text{ positive},\\
 ((\sigma t)_i)^{-1} & \sigma^{-1}i\text{ negative}.
 \end{cases}
$$

Indeed the denominator is $(\sigma t)_i$ and the numerator is either
that same unit or one. The [dual sequence](ParameterSequences.md)
uses the negative section instead.

Both `RootOrbitUnits.pairEquiv` and `RootParameter.pairEquiv` restrict
coordinates constant on opposite pairs to functions on the positive
embeddings. The inverse evaluates a function at `Gauge.representative`,
which changes $i$ to $i\circ\tau$ exactly when $i$ is negative. The
involution law makes this representative independent of the sign.
The two `pairEquiv_smul` lemmas compute the resulting actions by taking
the positive representative of the preimage, with the field action on
the resulting unit only on the geometric side.
