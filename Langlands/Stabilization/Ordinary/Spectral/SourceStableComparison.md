# Removing unipotent restrictions on a union of spectral components

Arthur, *A stable trace formula III*, §5, Lemma 5.1(b) on p. 63 and
its proof on pp. 69–71, removes the double-zero condition with the
other local factors fixed. The proof of Corollary 5.2 on pp. 71–73
uses this on the parabolic components. The following are conditional
one-place results on ordinary source tests. The linear map \(B\) sends
the variable local test to the global level. The spectral label and the
real parameter are fixed throughout.

`SourceComparison` specifies sufficient input on a component cut out by
the vanishing of the outside rows. It requires a `SourceLaurentFamily`,
`SourceDescent` for a class of test families containing the extension
of \(B\), and orbital expansions in the span of `sourceSpectralPieces`.
For each free height the latter are needed for one central point in each
height class meeting the centre, in one unipotent basis. The spectral
coordinates of the Laurent family are existential. Its transform,
descent and orbital formulas all refer to the same outside rows.

`SourceComparison.remove` applies to the span of the endoscopic minus
ordinary difference form and the residual form whenever the group is
quasisplit. For a general group the residual generators are indexed by
proofs of quasisplitness and so can be absent. The restricted vanishing
hypothesis concerns the particular form chosen. `SourceDescent.comparisons`
gives common finite samples for all generators on each free height. When
the samples vanish, the kernel of evaluation on the global test contains
the generators and hence the entire span. `density_of_basis` gives the
orbital densities in the basis defining the restriction. The Laurent
comparison now removes the double-zero condition throughout the component.
`SourceComparison.remove_stable` specializes this to the quasisplit
residual slice `stableForm`, corresponding to (4.2).

`remove_on_source_support` assumes the single-zero identity for tests
supported spectrally on a set \(s\). Assume stability of the span of
outside rows under exponential twists, `SourcePartition` at each free
height for the selected parabolic indices \(Q\), and the single-zero
condition on the remaining support \(s\setminus Q\) at each height.
For each index in \(s\cap Q\) require `SourceComparison` with the rows
outside that singleton. Decompose first by free height and then by
`SourcePartition.split`. On the remainder the initial identity applies.
On a singleton, the initial identity implies the double-zero identity
because the support is contained in \(s\) and double zero implies single
zero. Component removal proves the result there, and linearity gives it
on the whole space. Checking the spectral inputs, identifying the
allowed support for global products and proving the initial restricted
identities are separate requirements.
