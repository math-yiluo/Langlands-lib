# Symmetric convolution powers on the product of local covers

`KPArchRadial.HasSymmetricPowers` combines the scaled power condition for a
family $f$ with `HasSphericalSymmetry` of $f_1$, the member corresponding to
two factors. This internal condition allows one to verify the smoothing clause
of `KPTraceCoverData.CoverPowers` before taking a product.

`IsScaledPowerFamily.rescale` shows that replacing all $f_j$ by $d f_j$ for
$d>0$ replaces the scale $a$ by $da$. Reality preserves self-adjointness and
positivity preserves the sign of the scale. In the induction on the power,
convolving the rescaled initial function with $(da)^j d f_j$ gives
$d^2(da)^j a f_{j+1}=(da)^{j+1}d f_{j+1}$ by the convolution identity for the
original family. Scalar multiplication also preserves the symmetry.

For finitely many locally compact second-countable Hausdorff groups with
two-sided and inversion-invariant Haar measures, `HasSymmetricPowers.tensor`
uses the product Haar measure. The prescribed Borel measurable structure on
the product agrees with the product measurable structure. The scaled power
identity follows from `exists_scaled_tensor` for the identity homomorphism,
and `HasSphericalSymmetry.prod` and `HasSphericalSymmetry.smoothing` give
trace class at index one using integrability from the power identity.

For a totally complex number field, `KPTraceCoverData.complexCoverPowers`
applies this to the local `coverPower` families in rank $r+1$, allowing an
arbitrary positive scalar per infinite place, common to every index at that
place. `kpTrace_local_cover_Haar` gives the needed invariances.
`ComplexPlace.coverPower_scaled` and `ComplexPlace.coverPower_symmetry` give
the two properties of the local factors. The conclusion provides a Haar
measure and scale satisfying `CoverPowers` for the prescribed family, with
no condition on the factors at finite places.
