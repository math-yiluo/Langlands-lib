# Compact adjunction with an intersection of radicals

The common-Levi integrals used to factor the Weyl integral in AGIKMS v3,
§1.7 and §§2.1–2.3, can have a nontrivial common radical. This module
derives the unnormalized adjunction used in the comparison with Arthur,
§2.3, pp. 82–83, (2.3.8)–(2.3.10) and Proposition 2.3.1. It treats the
domain where the two reflected integrals are realized by absolutely
convergent weak integrals.

`RadicalExchange` records a common coordinate in the intersection and
two measured slices for the quotients. On the target radical, multiplying
the common coordinate and the forward slice in either order gives the
radical measure. On the source radical one uses the common coordinate
followed by the reverse slice. Both radical measures and the Levi measure
give mass one to their intersections with the same compact open subgroup.
The quotient measures are the images of the slice measures. The Levi
Jacobian on the target radical is required to equal the forward slice
Jacobian times the product of the two half moduli (conjugating the first).

`RadicalExchange.pairing` equates the two compact integrals against
the same ambient left invariant measure. The characters satisfy
$\overline{\chi(m)}\chi'(m)=1$. The proof evaluates both inner integrals
using `adjointKernel.forward` and `adjointKernel.backward`. Right invariance
by one open subgroup gives measurability and, with compactness and pointwise
integrability, joint integrability in the forward coordinates. Left
invariance under the common coordinate and the Levi transformation law
then give the equality by `CovariantIwasawaExchange.integral_exchange_covariant`.
The coordinate identities, Iwasawa decompositions and Jacobians are
hypotheses. Continuation and scalar normalization are separate steps.
