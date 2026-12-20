# Transfer of regular orbital distributions

`Langlands.Endoscopy.Tempered.orbitalTransfer` proves
[`OrbitalTransferStatement`](OrbitalTransferStatement.md). Write
\(A_q(\phi)\) and \(B_q(f)\) for the two weighted orbital sums. The
relation `LieMatches A B` means that these values agree for every row
\(q\). We verify the four clauses of `Transfers` for the expansions
formed by `CharacterGerm.onCharts`.

## Existence and Fourier compatibility

The module topologies make both vector spaces topological additive groups.
Finite dimensionality over the local field gives compact open exhaustions.
The symmetric nondegenerate forms and the fixed additive character give
self-dual bicharacters by `isSelfDualBicharacter_pairingCharacter`.
With these bicharacters and the given additive Haar measures, the transforms
in [`cosetTransfer`](CosetTransferProof.md) are precisely `pairingFourierSB`.
Applying that theorem to `CosetVolumes` and `CosetIntegrals` gives a match
for every source test and takes every matched pair to
\((\gamma\widehat\phi,\widehat f)\). Here \(\gamma\) is the supplied
`fourierTransferFactor`, with the source Weil index in the numerator.
These are the first and third clauses.

## Matching in the group charts

Fix a test and a neighborhood of the identity on each side. Intersect the
indices where the group test is supported in that neighborhood with those
where the chart realizes the normalized dilation. Both conditions hold
eventually. Since the two codimensions equal the same rank,
[`orbitMatching`](OrbitMatchingProof.md) applies with `OrbitalNeighborhoods`
and gives \(M(C_n\phi,C'_n f)\) eventually for each matched pair. The two
charts use the same scales \(t_n\), which need have no relation to the
unit \(s\) used below.

## The regular orbital identity

Fix a matched pair \(\phi,f\). On each side `InvariantFiber` supplies
continuity and invariance of the map, the finite cone condition on its
fiber through zero and square homogeneity of the regular and lower terms.
Together with the contraction hypotheses on \(s\) and the two `RegularSlices`
calculations, these give two applications of
[`regularRay`](RegularRayProof.md). Denote the normalized rays of the rows at
\(q_0\) by \(R_n\) and \(R'_n\), using their respective regular dimensions.
With weights \(\Delta\) on the source and \(1\) on the target we obtain
\[
 R_n(\phi) \longrightarrow \sum_o \Delta(o) D_o(\phi),\qquad
 R'_n(f) \longrightarrow \sum_p D'_p(f).
\]
For every sufficiently large \(n\), `CommonRay` gives a row \(q\) and a
scalar \(c\), both allowed to depend on \(n\), such that
\[
 R'_n(f)=c B_q(f)=c A_q(\phi)=R_n(\phi).
\]
The middle equality uses the match at \(q\). No division by \(c\) is
needed. Uniqueness of the limit of eventually equal sequences identifies
the target sum with the weighted source sum, proving the fourth clause.
