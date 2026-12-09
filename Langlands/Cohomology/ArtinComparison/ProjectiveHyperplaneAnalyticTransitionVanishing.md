# Cohomological vanishing for hyperplane transitions

`ProjectiveSpaceAnalyticHigherVanishingAt` is the eventual vanishing of each positive cohomology degree of a coherent holomorphic module after sufficiently large nonnegative twists in a fixed projective dimension. The bound can depend on the degree and the module.

Assume the vanishing-germ comparison for closed immersions and the coherence of the scalar unit on the hyperplane. The kernel and cokernel of multiplication by the hyperplane equation are coherent because the original module and its degree-one twist are coherent. Their presentations as closed direct images then come from coherent modules on the hyperplane by `complexAnalyticClosedCoherence`.

`ProjectiveHyperplaneAnalyticTransitionVanishingStatement` transfers eventual vanishing from the hyperplane to the transition kernel and cokernel in any specified positive degrees. The closed projection formula and cohomology of a closed direct image identify the cohomology of each ambient twist with the cohomology of the twist on the hyperplane. Exactness of the iterated degree-one twist functors identifies the resulting twists with the kernels and cokernels of the iterated maps. This is the vanishing step for the hyperplane-supported terms in Serre's proof of GAGA, Lemma 8.
