# Coherence of projective analytic twists

`ProjectiveSpaceAnalyticTwistCoherenceStatement` says that tensoring a coherent holomorphic module on complex projective space with the analytification of \(\mathcal O(d)\) preserves coherence for every integer \(d\).

`projectiveSpaceAnalyticTwistCoherence` uses the addition and zero isomorphisms for the analytified twists to identify the twist of degree \(-d\) as a tensor inverse to that of degree \(d\). Holomorphic scalar stalks are local rings, so the invertible twist line admits a trivializing open cover. On each member of this cover, restriction commutes with the sheaf tensor product. The trivialization and the tensor unit isomorphism identify the restricted twisted module with the original module restricted to the same open. Coherence follows from the local criterion for a sheaf isomorphic on a cover to restrictions of a coherent module.

This is the locality of coherence for the twists \(\mathscr F(d)\) used in Serre's proof of Lemme 7. [Serre, *Géométrie algébrique et géométrie analytique*, n° 16](https://doi.org/10.5802/aif.59).

The tensor inverse and the local trivialization use the criteria for invertible modules on a locally ringed space. [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K), [Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M).
