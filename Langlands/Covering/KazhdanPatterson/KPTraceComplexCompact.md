# Compact symmetry for a complex covering test

`KPArchRadial.ComplexPlace.splitUnitary` consists of the elements whose
coefficient in the split extension is one and whose projected matrix is
unitary. This subgroup gives an internal realization of the finite
translate criterion compatible with products of different local groups.

`HasCompactSymmetry.of_polar` handles a biinvariant function when the
anti-involution inverts the given subgroup and each element factors as a
subgroup element times a fixed point. Biinvariance then implies invariance
under the anti-involution. Take the trivial finite subgroup and the entire
group for support. The translate expansion has just one term.

For `coverTest_compactSymmetry`, the anti-involution `splitAdjoint` fixes
the split coefficient and takes the projected matrix to its conjugate
transpose. Thus it inverts `splitUnitary`. Polar decomposition of the
projected matrix gives a unitary factor, which lifts with coefficient one.
Removing it leaves an element with Hermitian projection fixed by the
anti-involution. The phase is trivial on `splitUnitary`, so biinvariance
of the linear test gives biinvariance of the covering test. The scaled
complex covering powers satisfy the criterion by the corresponding
biinvariance of radial convolution powers.
