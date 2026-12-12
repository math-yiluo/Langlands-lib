# Frobenius quotients and holomorphic Schwartz preimages

The reduction follows the passage from a minimal inducing pair on the Levi to a general parabolic pair in Bernstein and Krötz, *Smooth Fréchet Globalizations of Harish-Chandra Modules*, §§10–11. The source of the quotient in this formulation is the smooth adjoint Frobenius lift from minimal normalized induction at the Hermitian-dual exponent.

`surjective_frobeniusSmoothLift_of_finiteDimensional` uses the density of compact-finite smooth vectors in the Hilbert space. Their linear image is closed in finite dimension, so evaluation of the Frobenius lift at the identity reaches every Hilbert vector. The covariance of a full pair expresses each section as the inverse orbit of its value at the identity, which gives surjectivity on sections.

`coverMRefinementEquiv` identifies the compact inducing group of the minimal pair on the covering Levi with the compact inducing group of the ambient minimal refinement. The equality of mapped subgroups gives surjectivity, and the inclusion into the ambient cover gives injectivity. Pullback by the inverse equivalence transports the Jacquet inducing action. The transported action is jointly continuous, irreducible, and unitary, and its finite dimension gives compact admissibility.

`hasHolomorphicSchwartzPreimages_of_frobeniusSurjection` applies the Levi quotient theorem to the smooth Frobenius lift once it is surjective. `hasHolomorphicSchwartzPreimages_of_finiteDimensional` takes a minimal refinement, obtains the compact Jacquet eigenquotient on the Levi, and uses the finite-dimensional surjectivity theorem. The latter applies to any parabolic pair of an inner-type real reductive group with finite-dimensional admissible unitary inducing data on a finite central cover.
