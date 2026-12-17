# Discrete series on the zero Levi of the identity component

Let \(P\) be a parabolic pair of a real reductive group \(G\), with zero Levi \(M\). The zero Levi of the component pair is identified with \(M\cap G^\circ\) by `componentPair_zeroLevi`. For any irreducible discrete series \(\sigma\) of \(M\), `ParabolicPair.exists_discreteSeries_componentCoefficient` gives a finite orthogonal sum of irreducible unitary discrete series for the action of this intersection on the Hilbert space of \(\sigma\). The summands can have multiplicities. This is the coefficient that occurs in `componentInductionEquiv`.

## Finite length

`HilbertRepresentation.pullbackAlong` composes the action with a continuous group homomorphism \(f:H\to G\). For an irreducible unitary action and an image of finite index, `exists_isOrthogonalSumOf_pullbackAlong` derives the orthogonal decomposition from the chain condition in `FiniteIndexUnitaryRestrictionProof`. The orthogonal complements of an increasing sequence of closed invariant subspaces are invariant under the image and form a decreasing sequence. Some term equals its intersection. Taking orthogonal complements again excludes strict increase at the next step.

Apply `exists_finiteOrthogonalIrreducibleDecomposition_of_no_strictMono` to the whole space. Enumerate the finite set of subspaces and use the subtype inclusions as equivariant isometries. The orthogonal family has supremum the whole space, so its Hilbert sum is surjective. The index type is finite, hence the sum is an ordinary finite sum.

## Square-integrability

`RealReductiveGroup.exists_discreteSeries_pullbackAlong` treats open embeddings between groups equal to their norm-one subgroups. The image is clopen and contains the identity component, which has finite index by `compactCartanIdentityComponent`. To see that the irreducible summands are discrete series, transport Haar measure from the norm-one subgroup of the ambient group by `fullSliceEquiv`. The result `discreteSeriesHilbertCoefficients` gives square-integrability for all Hilbert coefficients. Pull Haar measure back along the open embedding. Its pushforward is the restriction to the image, so square-integrability passes to the pullback. The equivariant isometric inclusions identify each summand's coefficients with such pullbacks. The same coefficient criterion and `isAdmissible_of_isIrreducible_isUnitary` give the discrete-series assertion.

For the component pair the inclusion is an embedding by composition with subtype inclusion. Its image is the preimage of the open identity component in \(G\). Both norm-one hypotheses follow from `zeroLevi_zeroGroup_eq_top`.
