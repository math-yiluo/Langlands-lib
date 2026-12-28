# The component group and chamber-preserving transporters

`DescentFixedStatement` gives the Weyl identification in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.8.4(7),
pp. 921–922, conditional on the normalizer data. Write $p=(\mu,\omega)$
for the normalized pair. The action on Weyl elements is
$w\mapsto\omega(\sigma)\sigma(w)\omega(\sigma)^{-1}$.

`Diagram` uses coordinates transported to the rational representative.
`C` supplies its centralizer inclusion and component quotient. `N` is the
ambient normalizer used for lifting Weyl elements and `B` its inverse image
in the centralizer. Their maps to the Weyl group agree there. The inputs are

* the centralizer description as a stabilizer, a torus map with trivial
  Weyl image and lifts whose actions on the point differ from the identity
  by a torus element,
* existence of a chamber-preserving representative for each component,
  triviality of the component for trivial Weyl image, and membership of the
  Weyl image of the kernel in the connected centralizer Weyl group,
* the normalizer transport of (8)–(9). This supplies a representative of the
  conjugate component with the twisted Weyl image. Chamber preservation of
  this representative is deduced from normalization and the pinned actions.

The conclusion is an injective homomorphism from the component group onto
the Weyl elements preserving the coordinate and positive system. It computes
the image of every chamber-preserving representative and intertwines the
two Galois actions. The fixed components therefore correspond to the aligned
self-transporters of `Chambers.fix`. Applying `DescentComponentsStatement`
gives the order of `fix` as the product of the size of (5) and the rational
index. These claims concern the supplied normalizer diagram. Establishing
its geometric inputs and identifying (5) with the original conjugacy fibre
are separate problems.
