# Parameters of spherical induction from covered block spaces

Fix a proper standard Levi, a KP cover in each block rank, and a family
of genuine discrete summands on the individual covered blocks of the
ambient group. `KPTraceCoverData.HasBlockInduction` is a local condition
at a tame place. It asks for an irreducible admissible genuine Levi model
in a unitary space with dense images in a given subspace, and a continuous
multilinear map of the block quotient spaces into that space. The map must
be nonzero on the product of the discrete summands and take that product
into the given subspace equivariantly under the local determinant-power
block product. The specified parameter must be the spherical parameter
of normalized induction of the Levi model, with one-dimensional fixed
space for the tame splitting.

`KPLeviParameter.of_blockInduction` assumes that condition for almost
all places and all uniformizers there, with the same global block data.
Under Mezo's Assumption 1, matching coefficient characters, compactness of
the additive adelic quotient and the indicated identifications of finite
completions, it gives a proper Levi parameter for `KPGenuineBlockSystem`.
The result is conditional on the block data and maps. The maps and the
unitary spaces may vary with the place.

For the proof, `ofCoveredBlock` realizes the individual discrete
summands on the lower-rank KP quotients. For any choice of their local
models, `ofCoveredBlock_dense` supplies density on the original block
quotients. `HasEquivariantBlockMap.metaplecticTensor` then identifies the
inducing Levi representation as a metaplectic tensor product. Normalized
induction preserves admissibility and the ambient central character.
Choose a nonzero integral fixed vector using the dimension hypothesis.
The genuine action on this vector identifies the restriction of the
central character to the coefficients. The identity map on the induced
representation gives `HasInducedLeviLine`, so `of_inducedLeviLine`
applies.
