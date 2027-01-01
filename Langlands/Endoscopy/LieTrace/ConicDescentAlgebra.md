# Algebra for descent from the rational triple cone

For a nondegenerate symmetric form and complementary orthogonal subspaces,
a dimension count identifies each with the orthogonal complement of the
other. In particular each restriction is nondegenerate. For an invariant
form the centre pairs trivially with all brackets, hence with the derived
ideal (`center_orth`).

The characterization `ConicHowe.mem_tripleCone_iff` gives stability under
nonzero scalar multiplication. For a Killing subalgebra, restriction of
adjoint nilpotence followed by Jacobson–Morozov for a nonzero element gives
the required inclusion of cones. In a semisimple element's adjoint
centralizer the ambient derived and nilpotence conditions imply membership
in the centralizer's derived ideal by
`mem_derived_adjointCentralizer_of_isNilpotent_ad`. Adjoint nilpotence
restricts as well, so the same cone characterization applies. When the
centre is zero, the entire algebra is derived. If the semisimple part of
a point had zero adjoint action, its adjoint action would equal that of
the nilpotent remainder. This proves `jordan_nonzero` off the cone.

Finally a triple in a Lie subalgebra is an ambient triple. Each weight
automorphism of the ambient triple preserves the subalgebra since its
integral weight spaces span it by `triple_weight_span` and
`integralSl2Weights`.
