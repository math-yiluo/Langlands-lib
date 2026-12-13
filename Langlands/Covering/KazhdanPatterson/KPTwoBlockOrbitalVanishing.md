# Nonelliptic orbital vanishing on a cover from two-block constant terms

`HasZeroKPTwoBlockConstantTerms` requires that the integrals of a function
along all two-sided translates of the lifted standard two-block unipotent
radicals vanish for every Haar measure on each radical. The lift is the
canonical unipotent splitting of a locally split central extension of the
general linear group by roots of unity of order nonzero in the local field.

`hasZeroKPNonellipticOrbits_of_twoBlock` gives the nonelliptic orbital
vanishing condition `HasZeroKPNonellipticOrbits` for a measurable function
satisfying this criterion, with two-sided Haar measure on the cover. The
argument adapts `BaseChange.twoBlockConstantTermOrbitalVanishing`. The
integral is zero by convention when its orbital pullback is nonintegrable.
Otherwise conjugate by a lift of the linear change of basis to arrange that
the projection is a two-block Levi element with coprime block characteristic
polynomials. Transport both centralizer and quotient measures by conjugation.

The centralizer projects into the linear Levi and hence normalizes the lifted
radical. The compactness condition of
`twistedOrbitalIntegral_eq_zero_of_integrable_unipotent` follows from
`exists_isCompact_glCentralizer_mem_unipotent_mul` by properness of the
projection. Finally `integral_kpRadical_conj_eq_zero` changes variables on
the lifted radical by the automorphism sending $u$ to
$\delta^{-1}u^{-1}\delta u$. This is the transport of
`BlockShape.twistContinuousMulEquiv` through `kpRadicalLinearEquiv`.
The pushforward of Haar measure is again Haar, so the resulting integral
vanishes by the constant term hypothesis.
