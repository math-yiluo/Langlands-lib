# Signed squares in real spin coordinates

In the real double cover with determinant twist $c$, `realSignedSquare`
sends a matrix $x$ and a fixed sign $b\in\mathbb Z^\times$ to
$$
  (\det x,\det x)_{\mathbb R}^{-c}\ b\ \tilde x^2,
$$
where the first two factors are included in the central kernel and
$\tilde x$ is any lift of $x$. This specializes the two corrections in
`kpTraceStarCoordinate` to degree two and expresses them in the real
spin model.

`projection_realSignedSquare` gives $x^2$ downstairs. Conjugation by
a lift commutes with the construction by `kpNthPowerLift_conj`, as
determinant is invariant under conjugation. The square of a lift is
continuous as a function of $x$ by descent along the quotient map of
the cover. The real Hilbert self-pairing is constant on each side of
the clopen partition by determinant sign. Together these facts give
`continuous_realSignedSquare` for fixed $b$.

`realPlaceSpinIso_star` transports the arithmetic star coordinate at a
real place. The coefficient isomorphism preserves integer signs, and
`realPlaceRootsEquiv_kpNumberFieldPlacePairing` carries the determinant
correction to the real one. The image of the section can be used to
compute the square because the kernel is killed by two.

Finally `coverOrbitalIntegral_realSignedSquare` rewrites the cover orbital
integral as an ordinary orbital integral at the original root. Its test
first changes the matrix to real coordinates, takes the signed square,
then evaluates the cover function in these coordinates. The conjugation
identity gives equality of the integrands on the same quotient, without
a change of measure.
