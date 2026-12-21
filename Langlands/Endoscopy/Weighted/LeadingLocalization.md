# Localization for invariant grade tests with Arthur weights

`LeadingLocalizationStatement` formulates the invariant-test case of Waldspurger, *Endoscopie et changement de caractéristique. Intégrales orbitales pondérées*, §6.9, pp. 1805–1809, with the toral notation of *Endoscopie et changement de caractéristique* (preprint), §5, pp. 48–52. It treats the case where at least one absolute root disappears. It is a pair of identities, one over each local field. There is no hypothesis that the orbital integrals over the two fields agree.

## Inputs

Work over two nonarchimedean local fields framed over the same finite residue field, with the Waldspurger prime bound for an upper bound on the absolute character rank. The `Inherited` data realize a common transport $t$ on roots $R$ with root vectors normalized by the same words. They specify an ambient group $G$, Levi $M$ with roots $S$, a special base and a system of rational parabolics over each field. The metric is invariant for $t$. The base is admissible at depth zero. At a position $v$ admissible at depth $d$ take full compact models with a common residual action and a function $\varphi$ on the finite grade invariant under that action.

`Inherited.LeadingInput` gives rational vectors $z,x$ in the Levi. In the orbit torus obtained by the geometric transporter $g$, their coordinates $Z_0,X_0$ satisfy `LeadingPair`. Thus $Z_0$ has leading vector $Z$ at depth $d$, and vanishes exactly on the surviving roots

$$
 T=\{\alpha\in R:Z(\alpha)=0\}.
$$

The vector $X_0$ is strictly deeper and regular on $T$. The input integral is taken at $z+x$ with the indicated stabilizer containment and normalized `OrbitMeasure`. The two fields use the same $Z$ and paired geometric transporters in the Levi. The lifts themselves belong to their respective fields.

## Centralizers and identity

`Inherited.Centralized` supplies an actual ambient centralizer $H=G_z$ and Levi centralizer $M_z$ with roots $T$ and $S\cap T$. Both inclusions are closed and represent the indicated Lie element centralizers. Their square with the Levi inclusions commutes. The new orbit torus is identified on every toral tangent vector with the original one via the Levi centralizer inclusion. The rational vector $y$ used in the new integrals maps to $x$. The new transports and admissible special base are common, the metric remains invariant and the two new orbit transporters are paired.

The conclusion gives a common finite list of `LeadingBlock` data. In each field `Centralized.Expands` and `Centralized.Evaluates` express the identity

$$
 J_M^G(z+x,\varphi_v)=
 \sum_j\left(c_j J_{M_z}^{H}(y,\psi_j)
       +\sum_l c_{jl}J_{M_z}^{L_{jl}}(y,\psi_{jl})\right).
$$

Here each test denotes its inflation from the specified grade. Every $L_{jl}$ is a proper intermediate rational Levi of $H$, realized by `Inherited.Lower`. Its roots, restricted transport, position, depth, grade test and coefficient come from a common `Correction`. The principal test and coefficient of each block are also common. All these positions and depths are admissible for their own transports. The integrals are `Chart.integral` with the corresponding hull weights, local bases, stabilizers and quotient measures. Either finite sum can be empty.

The form of the identity follows the separation into centralizer positions in (13), the splitting of the weight in (14)–(16), and the comparison of heights in (17) for applying §5.4. The translation in the leading grade and the discriminant ratio can be absorbed into the tests and coefficients. Invariance of the input test allows the preliminary averaging of §5.5 to be omitted, so no correction in an original proper Levi appears on the left.
