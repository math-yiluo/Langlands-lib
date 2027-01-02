# Whittaker filtrations at regular even orthogonal nilpotents

`Langlands.Endoscopy.Tempered.EvenRegularFiltrationStatement` is an
internal result for the comparison of regular coefficients in Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, Appendix D.4, p. 189. It extends
the polar filtration at the half-shift using the hyperbolic coordinates
and the binary middle plane of the quasi-split even orthogonal group.

Over a nonarchimedean local field $F$ of characteristic zero use the
special orthogonal group of $H^m\perp\langle 2,-2d\rangle$ with
$d\in F^\times$. Fix an additive character $\psi$ and scale
$c\in F^\times$. Assume the specified module topology, local compactness,
total disconnectedness and Borel structures, a chart given by the matrix
exponential taking zero to one, and linear maps $D(z)=[z,-]$.

For any nilpotent Lie element $y$ with $y^{2m}\ne0$ there is a rational
similitude $P$ taking $y$ by conjugation to half of `EvenShift.shift`.
It induces a continuous automorphism $\varphi$ of the group with continuous
inverse. The rank of $D(y)$ is $2m(m+1)$. For all choices of group Haar
measure and additive Haar measure on the Lie algebra, `PolarFiltration`
holds at $y$ for the trace pairing scaled by $c$, the inverse image of
`evenUnipotent` by $\varphi$ and the pullback of `evenWhittaker` for
$\psi,c$. Applying this criterion to a distribution requires a chart
volume identity and a normalized orbit patch.
