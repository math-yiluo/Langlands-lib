# Ordinary rays in matrix groups defined by fixed points

This is an internal criterion for ordinary constant terms in the principal
Jacquet comparison of Xu, Appendix A, equation (A.1). It uses a parabolic
descent with trivial twist on the ambient group and on the Levi.

`FixedBlocks` asks for a closed matrix embedding whose image is fixed
pointwise by an endomorphism of the general linear group and contains every
fixed point sufficiently near the identity. The endomorphism preserves the
opposite radical, the block Levi and the upper radical separately. The Levi
and upper radical of the descent are the preimages of their matrix
counterparts. These hypotheses allow the open subgroup of fixed points in
the image to have several components.

`OrdinaryRayStatement` assumes a block scalar in the image whose block
valuations strictly increase. It gives a central lift in the Levi. For each
weight trivial near the identity and each Levi test, all sufficiently deep
principal levels pull back to adapted compact open levels with compact Levi
preimage. The intended weight is the inverse half modulus. The translates
eventually satisfy `StrictAt` uniformly on each compact set in the Levi.
On the translates of any compact set
containing the nonzero locus of the test one also gets `OnRay`, right
invariance of the radical measure and the normalized Jacobian. The criterion
does not identify the matching classes of two groups.
