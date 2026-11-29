# Proof of cuspidal trace class and discrete decomposition

`Langlands.Automorphic.GroupSchemeFunctions.groupSchemeFullAEL2CuspidalSpectral`
proves `GroupSchemeFullAEL2CuspidalSpectralStatement`. Write \(S\) for
`fullAEL2CuspidalSubmodule`, the full almost-everywhere cuspidal subspace
of \(L^2\) of the positive rational quotient, and \(R(f)\) for
`fullAEL2CuspidalIntegratedAction` with left Haar measure on the full
adelic group \(G(\mathbb A_F)\). The proof proves the three conjuncts of
the statement separately.

## Closedness

`fullAEL2CuspidalClosedSubmodule` packages the unchanged submodule \(S\)
with the closedness supplied by `groupSchemeParabolicL2Closedness`. Its
`isClosed` field is the first conjunct.

## Trace class for smooth test functions

The second conjunct is the conclusion of
`groupSchemeFullAEL2CuspidalSmoothTraceClass_of_convolution`, applied to
`integratedActionConvolution`, the identity
\(R(\varphi\star\psi)=R(\varphi)\circ R(\psi)\) for the integrated
isometric action. That reduction writes a test function as a finite sum
of convolutions \(\varphi_j\star\psi_j\) of test functions by
`IsAdelicTestFunction.exists_eq_sum_convolution` (Dixmier–Malliavin).
Each \(R(\varphi_j\star\psi_j)\) is a product of two Hilbert–Schmidt
operators, hence trace class, and a finite sum of trace-class operators
is trace class.

It remains to prove its hypothesis: \(R(f)\) is Hilbert–Schmidt for every
compactly supported continuous \(f\) satisfying `IsAdelicTestFunction`.
`affineLinearEmbeddingStatement` gives a closed immersion of \(G\) into a
general linear group. `exists_positiveMatrixEmbedding_of_isClosedSubgroup`
turns it into a closed matrix embedding of positive size; the size changes
only when the adelic group is trivial. The commutator input is
`adelicDifferentialCommutator_of_smooth` for the smooth dimension of the
connected reductive group. With this embedding,
`groupSchemeCuspidalConvolutionCompact` makes \(R(f)\) both
Hilbert–Schmidt and compact for every smooth test function; the proof
uses the Hilbert–Schmidt half. That theorem bounds the point evaluations
of each smoothed cusp vector by rapid decay of cuspidal functions and
makes the bound uniform in the \(L^2\) norm by the uniform boundedness
principle. It then applies the uniform-evaluation Hilbert–Schmidt
criterion `hilbertSchmidtUniformEvaluation`.

## Hilbert sum with finite multiplicities

`groupSchemeFullAEL2CuspidalCompactness` proves that \(R(f)\) is compact
for every compactly supported continuous weight \(f\), not only for smooth
test functions. It approximates \(f\) in \(L^1\) by left convolutions with
smooth test kernels, whose operators factor through compact smooth-test
operators. This discharges the compactness premise of
`groupSchemeFullAEL2CuspidalDecomposition`. That theorem gives a set of
nonzero closed invariant subspaces of \(S\) whose only closed invariant
subspaces are \(0\) and themselves, whose inclusions form an internal
Hilbert sum of \(S\), and in which each member is equivalent to only
finitely many members by an isometric intertwiner for the original right
action. Its conclusion is the third conjunct.

## Correspondence with the source

The source is Getz–Hahn, *An Introduction to Automorphic Representations*
(2024), registered as `getz-hahn-2024-automorphic-representations`,
SHA-256 `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
Theorem 9.1.2 (Gelfand and Piatetski-Shapiro) and Corollary 9.1.3 are on
printed p. 241 (PDF p. 253), and Lemma 9.2.1 (closedness) is on printed
p. 242 (PDF p. 254). The operator steps are Lemma 9.3.1, Corollary 9.3.2
and Lemma 9.3.3 on printed pp. 247–248 (PDF pp. 259–260).

The source derives Corollary 9.1.3 from trace class: trace class implies
Hilbert–Schmidt, and Hilbert–Schmidt implies compact (Corollary 9.3.2).
Compactness along a Dirac sequence then gives the decomposition by
Lemma 9.3.1. The Lean proof gets compactness directly from the
Hilbert–Schmidt property of smooth tests and extends it to all continuous
compactly supported weights by operator-norm approximation, as the
decomposition theorem's premise requires. Trace class follows Lemma 9.3.3:
uniform evaluation bounds give Hilbert–Schmidt operators, and
Dixmier–Malliavin factorization gives trace class.

The source integrates smooth functions on \(A_G\backslash G(\mathbb A_F)\).
The Lean statement integrates compactly supported continuous weights on
the full group \(G(\mathbb A_F)\) satisfying `IsAdelicTestFunction`,
acting on \(L^2\) of the positive rational quotient. The paired Markdown of
`GroupSchemeFullAEL2CuspidalSpectralStatement` explains that comparison.
