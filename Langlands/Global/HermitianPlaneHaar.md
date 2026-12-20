# Additive volume under adelic Hermitian isometries

Fix a finite dimensional simple rational algebra with involution. Consider
the extended Hermitian form given by a diagonal block with symmetric unit
coefficients and a hyperbolic plane. The adelic action here evaluates the
inverse isometry on each component.

`compactOpenPlaneTest` takes a Schwartz function of the real vector and
sets it to zero outside a compact open set of finite vectors. As in
`HermitianBoxRow`, the real basis coordinates give a continuous linear
isomorphism to the archimedean rows. The finite coordinates give a
homeomorphism to finite rows. These exhibit the test as a pure
Schwartz–Bruhat function in row coordinates. Precomposition by an adelic
isometry changes the real factor by a continuous linear automorphism and
takes the preimage of the compact open set under a homeomorphism. Thus
`compactOpenPlaneTest_action` gives a Schwartz–Bruhat test again.

A smooth compactly supported real function taking value one at zero and
the finite vectors with integral basis coordinates give such a test with
value one at zero. For this test and its pullback, `planeFourier_properties`
gives integrability of the transform and absolute summability on lattice
translates. Inversion at zero therefore holds for both functions.
`measurePreserving_adelicPlaneAction` now applies
`measurePreserving_of_phaseInversion`. Since the character is invariant,
the square of the positive Haar scaling factor must be one.

`exists_compact_plane_hits` extends the lattice argument of
`exists_compact_frame_hits`. Regularity and infinite total volume supply a
compact set of mass greater than one. Every preimage under the isometry
action has mass greater than that of `planeDomain`. Two distinct lattice
translates of that preimage intersect by
`exists_pair_mem_lattice_not_disjoint_vadd`. The difference of the lattice
vectors is nonzero and its image belongs to the compact difference set
of the original compact set, independent of the isometry.
