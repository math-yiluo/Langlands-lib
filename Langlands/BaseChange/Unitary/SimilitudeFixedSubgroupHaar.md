# Haar measure on fixed subgroups

The scheme equalizer of an automorphism and the identity represents the fixed
subgroup on all tests. It is a closed affine group of finite type and is smooth
in characteristic zero by Cartier's theorem. Its rational points carry the
subspace topology by the closed immersion. Applying representability to the
dual numbers identifies its Lie algebra with the fixed space of the ambient
differential.

The restricted adjoint actions have determinant of square one by the
fixed-space determinant argument. Their additive Haar scaling is one because
the square of the corresponding linear chart automorphism has determinant
one. Applying the ultrametric adjoint bound to each point and its inverse
gives modular character one. Continuous transport gives the same conclusion
on the subgroup of the ambient rational points.

The proof uses the equalizer construction in `EndomorphismFixedSubgroup`,
smoothness from `AffineCartierSmoothProof`, and the adjoint bound in
`LocalModularCharacter.AdjointBound`.
