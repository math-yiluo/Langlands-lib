# A compatible quotient measure for a real Jordan orbit

Let $G=\mathrm{SL}_2(\mathbb R)$ and $J=\begin{pmatrix}x&\varepsilon\\0&x\end{pmatrix}$ with $x^2=\varepsilon^2=1$. On $G_J\backslash G$, `chartVolume` is the pushforward of planar Lebesgue measure by `chartLift`. The chart on the orbit reads $(a-x,\log(\varepsilon b))$ from the first row $(a,b)$ of $g^{-1}Jg$ where $b\ne 0$.

`map_chartVolume` uses the pointwise identity of the chart after the lift. Thus the chart image has Lebesgue measure and the mass over the unit square is one. For any nonzero right-invariant quotient measure $\nu$ finite on compact sets, `eq_smul_chartVolume` proves

$$\nu=\operatorname{quotientScale}(\nu)\,\mathrm{chartVolume}.$$

Indeed, `ae_chart` from `RealConeMeasure` gives the converse chart identity almost everywhere using `chartLift_chart`. Lifting the measure computed by `map_chart` therefore recovers $\nu$.

## Compatibility with Haar measures

The matrix equations in `centralizer_iff` say that a matrix in $G$ centralizes $J$ precisely when the lower left entry vanishes and the diagonal entries agree. Such matrices commute, so a left Haar measure on $G_J$ is also right invariant. The centralizer is closed. Using right invariance of ambient Haar measure on $G$, `exists_compatible` applies the quotient measure existence theorem `compatibleMeasureExists`.

Fix any ambient Haar measure. Start with Haar measure $dc$ on the centralizer and a compatible quotient measure $\nu$. Write $s=\operatorname{quotientScale}(\nu)>0$. Replacing $dc$ by $s\,dc$ gives a compatible measure $\nu'$ with $s\nu'=\nu$ by `IsCompatible.smul_eq_smul`. Cancelling $s$ yields $\nu'=\mathrm{chartVolume}$. This proves `compatible_chartVolume`, with the centralizer normalization chosen relative to the given ambient measure.

Finally `chartVolume_orbital` obtains integrability for every `groupTests` input and identifies its ordinary orbital integral with `form hx he f`. This follows from compatibility, the scale-one calculation and `orbitalIntegral_eq` in `RealConeQuotient`. The normalization is derived from the logarithmic coordinates in `RealConeChart`.
