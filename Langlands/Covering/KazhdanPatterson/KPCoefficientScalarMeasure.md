# Normalizing the central measure by coefficients and scalar powers

`KPCoefficientScalarMeasureStatement` concerns a central extension of $GL_r(F)$ over a nonarchimedean local field, with positive rank, finite discrete abelian coefficient group $A$ killed by $n$, and $n$ nonzero in $F$. Assume the diagonal torus formula `torusPairing H c` and give the extension the topology of a local splitting. Use Borel measurable spaces on the field units and the centre $Z$ of the extension.

Write $\beta(a,z)$ for the product of the image of $a$ and `scalarPowerLift` of $z$. For each Haar measure $\mu$ on $F^\times$, `kpCoefficientScalarMeasure` supplies a Haar measure $\nu$ on $Z$ such that

$$
\int_Z \varphi(t)\,d\nu(t) = \int_{F^\times} \sum_{a\in A} \varphi(\beta(a,z))\,d\mu(z)
$$

for every continuous compactly supported complex function vanishing outside the image of $\beta$. This normalization includes the full multiplicity of the fibres and is useful for comparing central averages.

The proof derives the formula from `kpCoefficientScalarTopology` and uniqueness of Haar measure. Properness onto the open image makes the pushforward of counting measure times $\mu$ a Haar measure there. Pulling back an ambient Haar measure along the open inclusion gives another Haar measure on the image. Scale the ambient measure by the positive ratio of the two measures. Its restriction is then the pushforward. Restrict the integral using the vanishing hypothesis, apply the pushforward formula and integrate first against counting measure by Fubini's theorem.
