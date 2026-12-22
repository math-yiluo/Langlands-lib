# Detecting constituents at a fixed Hecke bound

`HeckeDiscrete.HasSignedBound` asks for a scalar action of the signed sum of
squares on the smooth vectors in each chosen copy belonging to a set of
constituents. The scalar may depend on the copy. Its real part must have a
common lower bound. `SameEllipticOperator` compares two lists of tangent
directions by equality of their shifted elliptic operators on the ambient
smooth domain of the canonical action.

These conditions connect the compact derivative estimate of
`HeckeCompactSquares` with the counting argument of `HeckeSpectralWindow`.
Given a counted spectrum and an adapted frame inducing the same operator,
`hasSpectralBound_of_signed` turns a signed bound into a uniform upper bound
for detecting eigenvalues at the compact open level of the tests.
`exists_character_support_of_signed` then gives a single finite set outside
which all the characters vanish on the entire Hecke bound.

To prove this, take any character with nonzero value on a test. Some vector
in the chosen irreducible copy has nonzero image \(w\) under the integrated
action, since otherwise the compressed operator and its trace vanish. The
image belongs to the copy and satisfies all the relations among the left
translates of the test. Thus \(w\) is fixed by the given finite level and
each function \(k\mapsto\langle\pi(k^{-1})y,w\rangle\) belongs to the finite
coefficient space of the Hecke bound.

The finite-level subspace of the copy is closed and stable at infinity by
commutation of the two adelic factors. Apply
`AdaptedFrame.exists_detectingEigenvector` there to get a smooth unit
eigenvector \(y\) pairing nontrivially with \(w\). The strong eigenvector
identity for the counted frame gives a smooth eigenrow with conjugate
scalar. Row symmetry makes the scalar real and the shift gives the lower
bound one. The signed action identity and the compact coefficient estimate
now bound the eigenvalue norm uniformly. Membership of the copy in the
discrete part identifies this vector with an element of the corresponding
counted block. The argument assumes the signed bound and does not require a
formula for the infinitesimal character.
