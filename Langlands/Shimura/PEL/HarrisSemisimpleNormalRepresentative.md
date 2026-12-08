# Normal matrix representatives of semisimple Harris points

`HarrisSemisimpleNormalRepresentativeStatement` gives a real conjugator of multiplier one for each semisimple Harris point. The conjugate has a normal complex matrix at the distinguished place with respect to the ordinary positive definite Hermitian form.

For an elliptic point, `harrisMultiplierOneEllipticDiagonalization` gives a diagonal representative in the signature charts. Diagonal matrices commute with their conjugate transposes. Otherwise `exists_root_distinguished_of_not_isElliptic` gives an eigenvalue at the distinguished place with squared modulus different from the multiplier. The rank-one normal representative theorem gives a signature unitary conjugator at that place. The other places receive the identity, and `unitaryPointHom` lifts the resulting tuple to a real point of multiplier one.
