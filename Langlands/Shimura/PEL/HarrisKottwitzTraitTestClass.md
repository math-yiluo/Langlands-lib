# The regular elliptic class of a fixed tuple in Hodge position

`HasHodgeTranslate` asks that a twisted conjugate belong to the support of the local test in the quotient by the extension level. `hasHodgeTranslate_iff` expresses this as a double coset equality using the support formula from `KottwitzMinusculeSupport`.

`hasHodgeTranslate_shift` accounts for the shift used in `HarrisKottwitzRegularVirtualCount`. Write \(\sigma\) for arithmetic Frobenius and set \(x=\delta\sigma(y)\). Then
\[
 x^{-1}\delta\sigma(x)=\sigma(y^{-1}\delta\sigma(y)).
\]
Frobenius acts bijectively and preserves the extension level in both directions, by the matrix order calculation on the point and its inverse. Thus existence of a translate in the test coset is equivalent to existence of one in the coset of the twisted representative.

`HasHodgeTranslate.conditions` applies the matrix order lattice and determinant calculations to the same coset. `traitCMTriple_supported` combines this with the norm comparison of `HarrisKottwitzTraitCrystal`. It assumes the crystalline frame, the local support condition, a positive Frobenius power with its specified reflex place, division, and a nonzero value of the regular away test at the framed away entry.

`VirtualAdmissible.index` takes the elliptic triple quotient. Regularity passes to the chosen representative by stable conjugacy in the division case, as in `HarrisTaylorCMKottwitzRegularTripleFibres`. Quotient exactness and soundness give `VirtualAdmissible.eq_index_iff`. In particular `traitCMTriple_exists_index` gives the unique regular elliptic class whose chosen representative is equivalent to this framed triple.
