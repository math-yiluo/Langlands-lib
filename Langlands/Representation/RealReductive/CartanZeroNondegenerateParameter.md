# Nondegeneracy on the zero Cartan

`zeroCartanCompactRootExtension` extends a compact root on the Cartan in `⁰𝔤`
to the original Cartan by `zeroCartanProjection`. The complexified inclusion
sends the compact Lie algebra of `⁰𝔤` into the compact Lie algebra of `𝔤`,
since it preserves the involution on real vectors and the complex compact
algebras are spanned by their real forms. It sends a nonzero vector in the
compact root space to a nonzero vector in the extended root space. The
extended root space is a line, so it lies in the compact Lie algebra.

`isNondegenerateParameter_zeroCartan_of_no_negative_stabilizer` applies this
extension to each compact simple root of a positive system on the zero Cartan.
The pairing with the restricted differential equals the original pairing with
the extended root by `rootPairing_zeroCartanRootRestriction`. A zero pairing
would give a Weyl stabilizer of imaginary signature −1 by
`exists_negative_rhoCoverWeylStabilizer_of_compactRoot`. This proves the
nondegeneracy condition independently of the choice of positive system.
