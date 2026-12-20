# The explicit root product in the absolute factor

Let $S$ be the quotient torus of a diagram with coordinates as in
`DiagramRootChart`. The finite index runs over the Galois orbits of
indivisible restricted roots. `DiagramTransferRoots` gives the dual
torus point $s$, the two families of nonzero denominators $a_i,b_i$
and multiplicative characters $\chi_i$ extended by zero in the
corresponding root fields. The kind of each `factor` is determined by
multiplicability and the dual norm at $s$, as in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, I.2.2, pp. 32–33.
`regular` obtains all the nonvanishing conditions from the ambient
regularity test on the point of $S$.

## Separating the linear variables

Use a point $\epsilon$ killed by an integer prime to the residue
characteristic $p>2$ and a topologically nilpotent $X$ with exponential
$g$. Assume `TorusExponentialStatement`, the group bound for $S$ and the
finite splitting field hypotheses of `rootField_exponential`. Let $x_i$
be the differential of the norm character at $X$ and $m_i$ the positive
multiplier of `DiagramRootOrbit.scale` at $\epsilon$. The denominator in
the calculation with $x_i$ is $m_i b_i$. By `linear_eq` the linear
product is therefore

$$
 L(X)=\prod_{i\ \mathrm{active}}\chi_i\left(\frac{x_i/m_i}{b_i}\right).
$$

Here $x_i/m_i$ is `DiagramRootChart.lieValue`. Its identification with a
centralizer root evaluation under the diagram splitting hypotheses is
`lieValue_split`. Under ambient regularity at $\epsilon g$ the product
is nonzero by `rootField_regular_iff`. With tame characters,
`rootField_correctedDeltaII` gives `corrected_eq`, the factorization of
the corrected explicit term as `leading` times $L(X)$. The former is a
unit depending only on the fixed data and $\epsilon$.

## Absolute normalization on this torus

`absolute_eq` applies `mwAbsolute_corrected` to the absolute product of
I.6.3(13), omitting the discriminant. It gives

$$
 \mathrm{leading}\,L(X)\,\mathrm{typeThreeCorrection}
 \cdot\lambda_1^{-1}\lambda_Z\langle t,Z\rangle^{-1}.
$$

In particular the correction accompanies the use of the division by two
in Waldspurger's errata §2. The symbols $t,Z$ in the pairing stand for
the representatives of the pinned and Weil tori. This formula separates
the explicit calculation from the construction and compatibility of the
implicit data.

If $p$ does not divide the twist period, all $m_i$ have norm one. Assume
also that both denominators have norm one in each field and the
characters are trivial on elements of norm one. `normalization` gives
`leading` equal to one by the leading term calculation, and the
correction is one since two has norm one. Such characters are tame by
the ultrametric inequality. Thus `absolute_unramified` gives $L(X)$ for
the absolute factor when both extended character values and the pairing
are one. This last result requires these hypotheses on the individual
torus. It does not identify the implicit pairing on general tori or
assert that all contributing tori are unramified.
