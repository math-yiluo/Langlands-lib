# Individual orbital products and the stable comparison

`SimilitudePointwiseOrbitalDisintegration` states the measure and individual orbital integral assertions needed to obtain `SimilitudeOrbitalDisintegration`. It uses the same global data, test functions, matching conditions and normalizations. This formulation separates two steps in the geometric comparison for definite similitude groups, factorization of each orbital integral and summation over stable classes.

For the ordinary and twisted norm-one groups there should be single systems of compatible measures valid for all regular rational parameters in the comparison. On each pair of fibres the centralizer measures are transported from the ordinary parameter, preserving the rational subgroups at rational points. Ordinary values are invariant under conjugacy, and twisted values agree for points locally twisted conjugate away from the stabilizing place.

`SimilitudeOrbitalProduct` asks that for points in the indicated fibre agreeing with the reference point at infinity and outside a finite set $R$, the orbital integral equal a constant times the product of the specified local values in $R$. For the ordinary fibre the reference is the rational parameter, and a constant must exist for all sufficiently large $R$, even if the twisted fibre is empty.

For each choice of a twisted reference in the norm fibre, all sufficiently large $R$ must admit simultaneous factorizations with real orbital integrals as constants. The real norm conjugator identifies the real centralizers and transports their measures. The twisted real constant equals the ordinary one divided by the cyclic degree. The finite factors throughout use the given local measures. The real measures may depend on $R$ to account for the normalization of the complementary factors.

`SimilitudeOrbitalDisintegrationOfPointwise` states that these individual assertions imply the stable sum formulation. Its mathematical basis is finite distributivity over the product of local class lists, together with the local criterion for an empty norm fibre.
