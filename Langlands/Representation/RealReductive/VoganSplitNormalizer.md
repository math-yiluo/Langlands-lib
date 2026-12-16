# The split normalizer in a fine compact type

`compactWeylNormalizer` is the inverse image of `ParabolicPair.weylNormalizer` under the inclusion of the maximal compact group. It suffices to test forward invariance of the split Lie algebra. Its image under the adjoint action has the same dimension, so the inverse also preserves it.

`VoganRealRootTriple.splitTriple` expresses the bracket relations of the restricted root triple in the real Cartan triple formalism, using the abelian split Lie algebra. The reflection formula from `RealCartanRootReflection` shows that the positive quarter turn stabilizes this algebra. The negative quarter turn is its inverse.

For a fine compact type, `IsFineCompactType.differential_mem` proves that a complex subspace invariant under the split normalizer is stable under every real compact differential. Indeed the differential of a reduced generator is half the difference of the two quarter turns by `VoganCompactDifferential`. The bracket of two such generators acts by the corresponding commutator. The zero-weight compact directions exponentiate into the compact centralizer. Differentiating their matrix coefficients against the annihilator proves stability for those directions too. The spanning theorem of `VoganCompactGenerators` then gives the assertion by real linearity.
