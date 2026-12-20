# From point orbital integrals to generators

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.5.1, pp. 119–120, and II.2.1, pp. 259–260, use orbital
integrals on the ordinary test quotient and the support condition defining
geometric distributions. II.1.2, pp. 185–186 and II.2.3, p. 263 give the
weighted integral on equisingular orbits. `OrbitValuesStatement` is a
derived criterion for the generating sets used in these two settings.

Let $P$ present a test quotient and its class map as in `OrbitalSpace`,
with Hausdorff class space. Fix $x$ and suppose the character $\omega$
is trivial on its full stabilizer. In `OrbitMeasure` a group $M$ acts
through a continuous group isomorphism $e:M\to P.G$, and $Z\le M$ fixes
$x$. For a nonzero complex scale $c$ and a Borel measure $\nu$ positive
on nonempty opens of $Z\backslash M$, the normalized value is

$$
 c\int_{Z\backslash M} f(e(m)^{-1}x)\,\omega(e(m))\,d\nu(Zm).
$$

The stabilizer condition makes the choice of representative immaterial.
The inverse in the test is the convention for right conjugation.
`Descends` requires integrability for every test and vanishing of the
value on the kernel of the surjective test map. In particular this
hypothesis retains the ordinary orbital density input.

* `OrbitNeighborhoodStatement` gives a neighborhood of $x$ in which
  every $gx$ has $\omega(g)=1$. The orbit closure lies inside one
  finite-orbit fiber. A relatively open orbit in that closure must meet
  its dense orbit. This makes the orbit locally compact and permits use
  of the open mapping theorem on the orbit and the open kernel.
* `OrbitValueStatement` gives a unique functional representing the
  integral. Its pullback is supported on the orbit closure and has $x$
  in its support. Small compact open indicators in the neighborhood
  above detect $x$ by the positive mass of their inverse images.
* `HasValues` requires an integral satisfying `Descends` at every point
  in the given fiber with trivial stabilizer character, with its
  representing functional in the specified set. For a unitary character
  this gives `CoversFiber` by `ValueCoverageStatement`.
* `GeneratorCoverageStatement` applies character-equivariant spanning
  when the class space is also locally compact and totally disconnected.
  Coverage by such integrals for the generators of `WeightedDescent` on
  every fiber puts every finite-orbit functional in the deformation
  space. On one fiber `LeviSlices.PointFormulas` gives the local span by
  `LeviSlices.Orbital` functionals. Here the inclusion is injective and
  the map from the Levi subgroup to the acting group is continuous.
  The compatible Haar quotient measure in the Levi supplies $\nu$,
  the Levi discriminant factor supplies $c$, and the ambient formula
  uses the same centralizer measure and the product action on the two
  Lie algebra blocks. The convergence and kernel conditions in the Levi
  and the weighted ambient formula on the resulting functionals are
  hypotheses. The local span conclusion alone makes no assertion about
  properness of the family of conjugating cosets.
