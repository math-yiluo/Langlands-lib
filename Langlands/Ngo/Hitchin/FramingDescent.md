# Descent for the forgetful projection

This module proves the group scheme arguments used to compare the
framed and unframed ranks for Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §§4.9 and 5.6.

Consider locally surjective homomorphisms \(f:G\to H\) and
\(q:M\to\ker f\) for the fppf topology, with all three groups smooth
over an algebraically closed field and \(M\) affine. Assume that
points of \(\ker q\) are locally pulled back from ground-field points.
Separatedness makes \(\ker q\) a closed subgroup of \(M\).
The local constancy criterion gives a finite étale kernel and
`ReductionDescent.finite_etale` then makes \(q\) a finite étale cover.
Affineness descends along this finite flat surjection, and smoothness
descends along the smooth surjection. Thus \(\ker f\) is affine and
smooth. `ReductionDescent.of_kernel` descends both properties to \(f\)
along the sieve of local lifts.

`uniform` gives a single relative dimension for a smooth homomorphism
of smooth groups over the field. The absolute dimensions of the source
and target are uniform by translation. Restrict to each connected
component of the source and compose with the target structure map.
Additivity and uniqueness of smooth relative dimension show that the
same difference of absolute dimensions works on every component.
