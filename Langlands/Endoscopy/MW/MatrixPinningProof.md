# Proof of the matrix pinning comparison

`Langlands.Endoscopy.MW.matrixPinning` proves `MatrixPinningStatement`.

The construction `MatrixPinning.model` places the split Chevalley pinning
of the dual root datum, together with the given representation, in
`Cover.PinnedDualGroup`. Its torus points are `Ngo.dualTorusSections`.
To check their coordinates, express a character as `charOf` of its image
under the Chevalley identification of lattices. Evaluating `charOf` at a
section recovers the given complex character value, since the ring
isomorphisms between the global functions on $\operatorname{Spec}\mathbb C$
and $\mathbb C$ cancel. Thus the matrix torus is precisely the composite of
`Ngo.dualSection` with the chosen representation on complex points.

The centralizer and root assertions follow from `PinnedDualGroup.centralizer`
and `PinnedDualGroup.roots`. The same structure supplies injectivity,
membership over the identity, and the normalized simple root homomorphisms.

The last field of `TransferFactor.IsDualGroupData` asks for one lift
over each $w$ that acts correctly on both the torus and the simple root
homomorphisms. Take the lift implementing the pinned action in the
hypothesis. On the torus,
`Ngo.dualPointAction_section` gives the action through the star action of
$q(w)$. Rationality of the splitting makes the star action equal to the
ordinary Galois action on the root datum. Its coweight map acts by
$q(w)^{-1}$, as required for the action on dual points by precomposition.
For the simple roots, `MatrixPinning.roots` uses the root argument of
`Cover.PinnedDualGroup.weilSection` for a single pinned automorphism.
Its map on simple indices transports the normalized root parametrizations
by `SplitPinning.Iso.map_rationalPoint`, with the same complex parameter.
Applying the representation gives the required conjugation formula for
that same lift. This argument requires no compatibility between the
lifts over different elements of $W$.
