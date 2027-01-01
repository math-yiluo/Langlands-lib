# Whittaker filtrations at every split regular nilpotent

`Langlands.Endoscopy.SplitBC.SplitRegularFiltrationStatement` is an internal
application of the split polar filtration and rational cyclic orbit
classification to the ordinary regular coefficients in Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, Appendix D.4, p. 189.

Use the split symplectic or odd special orthogonal matrix group of rank
$n$ over a nonarchimedean local field of characteristic zero. Assume the
stated topological and Borel structures, an exponential chart containing
zero and taking it to the identity, and linear tangent maps given by the
matrix commutator. Fix an additive character and use the trace pairing.

There is one element $x$ in the rational torus orbit of the opposite
simple sum such that for every Lie element $y$ whose powers vanish
exactly from the defining matrix size onwards, a rational similitude
$P$ takes $y$ to $x$ by conjugation. The similitude induces a continuous
group automorphism $\varphi$ with continuous inverse. The element $y$ is
nilpotent, its tangent rank is $2n^2$, and for every group Haar measure
and additive Haar measure the condition `PolarFiltration` holds at $y$
for the inverse image of the pinned unipotent subgroup under $\varphi$
and the corresponding pullback of the pinned character. The construction
of the tests in this condition takes a chart volume identity and a unit
orbit patch as inputs.
