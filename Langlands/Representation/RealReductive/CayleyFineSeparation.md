# Distinguishing fine compact labels by singular rotations

Fix Vogan character data, theta-stable data and a fine compact label of the associated minimal pair. The subgroup `singularStabilizer` consists of the products of chosen singular rotations that preserve the inducing character $\delta$. A singular root here vanishes on the even chamber vector of `VoganSingularRoots`.

The $\delta$-eigenspace is one-dimensional by `inducingCharacterSpace_finrank_one`. The scalar action on any nonzero vector of this line gives `singularCharacter`, a homomorphism from the subgroup to $\mathbb C^\times$. Each scalar is nonzero by invertibility, and the representation law and cancellation on the nonzero vector give multiplicativity.

The main result `equivalent_of_singularCharacter_eq` says that equality of these characters for two fine labels with the same data implies equivalence of the compact pair modules. In particular this character distinguishes inequivalent labels.

## Proof

Choose nonzero inducing vectors. By `stabilizer_le_of_singular` in `VoganMatchedLines`, matching their scalar actions on the singular stabilizer suffices for matching on the whole character stabilizer. Indeed the zero Levi acts by the common character, and a suitable lift of each even reflection acts trivially on both lines. Use the zero integral direction as phase. Both twists are identities, as seen from the normalizer phase relation and the exponential of the zero adjoint map. The comparison in `VoganMatchedOrbit` gives a linear equivalence intertwining the normalizer actions. `VoganPhaseDifferential` gives the corresponding compact Lie algebra identity.

The lemma `group_intertwines_of_normalizer` extends these identities to the entire compact group. For each real compact direction the differential is diagonalizable by the argument of `VoganBottomSpectrum`. On each eigenspace the corresponding one-parameter group acts by the exponential of the eigenvalue times the parameter, so the linear map intertwines it. Fix a compact element $k$. The set of $j$ for which the map intertwines $jk$ is closed by continuity of matrix coefficients, contains $k^{-1}$, and is stable under left multiplication by compact one-parameter groups. The maximum argument `exists_mem_compactWeylNormalizer` in `VoganNormalizerFactor` puts a normalizer element $j$ in this set. Applying the intertwining relation at $j^{-1}$ proves it at $k$. This handles all components of the compact group.
