# The reduced identity component of a kernel and its proper quotient

For a nonzero homomorphism from a smooth quasi-compact commutative group to
an abelian scheme over an algebraically closed field, the reduced identity
component of the kernel is a smooth connected normal closed subgroup with
strictly smaller underlying range. Any smooth fppf quotient by this subgroup
whose target is separated and of finite type is proper over the field. This
is the properness step of Brian Conrad's *A Modern Proof of Chevalley's Theorem
on Algebraic Groups*, Lemma 2.4, manuscript p. 4.

`reducedKernelIdentityComponent` uses the reduction and the open identity
component of the full scheme-theoretic kernel of a homomorphism with separated
target. The two inclusions and the kernel inclusion give a closed immersion
into the original source. The core is smooth by smoothness of the reduced
subgroup over a perfect field and connected by its construction. Its range in
the kernel is open because the reduction induces a homeomorphism. It is
normal when the source is commutative. The full composite to the abelian
scheme is zero. If the inclusion into the smooth source were surjective,
it would be an isomorphism by reducedness of the source and the closed
immersion property, contradicting the choice of a nonzero homomorphism.

The proof takes the scheme-theoretic image group of the original map. It is
smooth by smoothness of the source, and proper by its closed immersion into
the abelian scheme. Composing with this monomorphic inclusion preserves the
kernel, so the reduced identity component is constructed using the projection
to the image. The quotient map kills it and the image projection descends by
`FppfHomDescent.hom`. The induced map from the original full kernel to the
kernel of the descended map is a base change of the smooth quotient map.
It sends the open range of the reduced identity component to the identity
point, which is therefore open.

The descended kernel is of finite type. Closed points are translates of the
closed identity point, and the Jacobson property then makes the underlying
space discrete. Compactness gives a finite underlying space.
`LocallyQuasiFinite.of_finite_preimage_singleton` and
`IsFinite.of_locallyQuasiFinite` give finiteness of the full kernel as a
scheme, including its nilpotents. The descended map is surjective because
the image projection is surjective. It is flat by dominance onto the smooth
image, and quasi-compact by Noetherianity of the source. Finiteness descends
from the kernel via `GroupScheme.isFinite_of_finite_kernel`, and composing
with the proper structure map of the image gives properness of the quotient.
