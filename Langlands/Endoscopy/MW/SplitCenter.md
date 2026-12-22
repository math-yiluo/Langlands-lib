# The split center of a twisted space

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.1, p. 3
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`),
define $A_{\widetilde G}$ as the largest $F$-split torus in
$Z(G)^\theta$. In a rational chart the automorphism $\theta$ is conjugation
by the origin. The definition works over any field. It also applies with
$G$ the underlying group of a Levi space and $\theta$ the automorphism
induced by an origin of that space.

`SplitCenter θ` gives a closed central embedding $i:C\to G$ of a split
torus with $\theta i=i$. Every fixed central morphism from a split torus
must factor through $i$. This strengthens the test by inclusions to a test
by all homomorphisms, which is useful for cocharacters. The embedding
makes the factor unique. The real space `C.parameters` uses
$\mathbb R\otimes_{\mathbb Z}X_*(C)$, writing the factors in reverse
order from MW as in [RealTorusSpace](../../Geometry/Building/RealTorusSpace.md).

`SplitCenterStatement` asserts existence for connected reductive groups,
uniqueness up to unique isomorphism over the group, and finite dimension
of the parameter space. It also gives the following comparisons derived
from the definition.

* For affine $G$, given an [ordinary split component](../../GroupScheme/Rational/Characters.md)
  $j:A\to G$, there are maps $d:A\to A$ and $u:C\to A$ with
  $jd=\theta j$ and $ju=i$. Postcomposition by $u$ is injective on
  cocharacters with image the fixed lattice of $d$. After real scalar
  extension it is injective with image the fixed subspace of the induced
  real endomorphism. These are fixed directions in the ordinary split
  component, regardless of any disconnected part of the fixed center.
* For the identity twist $i$ is itself an ordinary split component in
  the sense of `IsSplitComponent`.
