# Weak induction under arithmetic pullback of the upper field

Let two extensions of a number field be isomorphic over that field. If a
cuspidal class of the base is a weak induction of a cuspidal class on one
extension, it is a weak induction of the arithmetic pullback of that class
to the other extension. `WeakInductionUpperArithmeticComapStatement` states
this for independent field universes and independent universes for the lower
and upper spectral presentations. It uses the compact adele quotient
hypotheses of the cuspidal realization and spectral presentation API.

The proof uses `finitePlacesAboveCongr` to biject the places over each fixed
base place. The finite-place comparison lemmas in
`IsobaricWeakBaseChangeEquivarianceProof` preserve each ramification index
and residue degree. Reindexing the upper spectrum preserves the induced Euler
polynomial by reindexing its finite product, and the extension degree is
preserved by the algebra equivalence. The exact attachment theorem
`cuspidalSpectralArithmeticComap` supplies the reindexed spectrum of the
actual arithmetic pullback. The original lower spectrum is a witness on the
same cofinite set of base places.

This is a deduction from the Library's arithmetic weak induction relation,
its finite-place equivariance results, and its arithmetic pullback of cuspidal
spectral systems.
