# Recognizing compatible lifts by morphisms between induced objects

`Langlands.CategoryTheory.AdjunctionLift.InducedComparisonStatement` gives
two tests for the action condition `Intertwines` in `AdjunctionLift`.
Write composition from right to left. Fix $i\dashv r$, $i'\dashv r'$
and functors $F,E:A'\to A$, $F_b,E_b:B'\to B$ with comparison
isomorphisms
$$
 \phi_H:i H_b\simeq H i',\qquad \psi_H:r H\simeq H_b r'
 \qquad(H=F,E).
$$
Both pairs must respect the specified counits. A given isomorphism
$\alpha:F_b\simeq E_b$ prescribes the isomorphism
$\gamma=\phi_E(i\alpha)\phi_F^{-1}:Fi'\simeq Ei'$.

The action condition says that $\alpha$ intertwines the two maps
$riH_b\to H_b r'i'$ obtained from $r\phi_H$ followed by $\psi_H i'$.
It is equivalent to each of the following tests.

* For every $Z$ in $B'$, $\gamma$ respects the source counit
  $\varepsilon'_{i'Z}:i'r'i'Z\to i'Z$.
* For every $f:i'Y\to i'Z$, one has $\gamma_Z F(f)=E(f)\gamma_Y$.
  This includes maps outside the image of $i'$.

For an isomorphism $\beta:F\simeq E$, being a lift respecting both
comparison squares is equivalent to $\beta i'=\gamma$. If the target
$A$ is a regular epi category and $r$ is faithful, the second test is
equivalent to the existence of a unique such extension of $\gamma$.
Uniqueness fixes the base isomorphism and comparison maps throughout.

## Origin

This is a categorical refinement of the lifting argument in Cheng–Kaletha,
*The Aubert and Bernstein involutions for disconnected groups*,
`cheng-kaletha-2607-10660-v1`,
`Cheng-Kaletha--The Aubert and Bernstein involutions for disconnected groups--2026.pdf`,
folder SHA-256 `9894e267e32987bc2be0464b3fb1352ee163640ea3d9f6cb74d2898d2675ecea`,
PDF SHA-256 `4de66d85603dd8067815598b34f7d12ba3eef8fca6a8c120605c298e23b82d99`,
§2.6 pp. 12–14 and proof of Proposition 3.8.3 pp. 42–44. The tests come
from transposing the counit square and writing $f$ as the source counit
after $i'$ applied to its transpose. Existence uses the presentation and
lifting criterion in `Langlands.CategoryTheory.AdjunctionLift`. No
intertwining for particular functors is asserted here.
