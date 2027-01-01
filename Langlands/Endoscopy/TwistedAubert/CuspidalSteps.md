# Jacquet support induction with cuspidal source

Let $B,C$ be block shapes in positive rank and let $A$ be a smooth complex
representation of the Levi of $B$. Suppose its Jacquet spaces for all proper
standard refinements of $B$ vanish. We filter the normalized Jacquet module
$r_C i_B A$ using the corrected supports of
[CorrectedSupportFiltration](../../Representation/Aubert/CorrectedSupportFiltration.md).
For a set $\theta$ of permutations write $J(\theta)$ for the image under
Jacquet projection of sections supported on the union of Borel cells in
the two-sided core of $\theta$.

`WholeStep B C` records a minimal representative $w$ in $\theta$ such that
both $\theta$ and $\theta\setminus\{w\}$ are closed upward for strict
increases of inversion length, and the whole source block Weyl group maps
into the target block Weyl group under conjugation by $w$.
`WholeStep.pair` builds the actual open support pair for these sets. The
target can be changed to any shape for which $w$ stays minimal, since
minimality at this step is equivalent to membership in the corresponding
core.

`WholeStep.induction` propagates any property of subrepresentations from zero
to the full Jacquet module given propagation from $J(\theta\setminus\{w\})$
to $J(\theta)$ for every `WholeStep`. Its proof adds permutations in order
of decreasing inversion length. The empty and full sets give the endpoints.
A permutation outside the core leaves the core unchanged. A permutation
inside the core is minimal. If it splits a source block, `WholeStep.split_eq`
identifies the two consecutive subrepresentations as follows.

The quotient of the upper image by the lower is identified by
`correctedJacquetOrbitIso` and `padicParabolicOrbitJacquetComparison` with
the geometric piece for the two intersection refinements. The source
refinement must be proper, since the full source Levi in the intersection
would imply the whole condition by `whole_of_sourceLevi_top`. Thus
`geometricPieceFunctor_subsingleton_of_proper_source` applies. Each upper
vector has zero class, so belongs to the lower image. This leaves exactly
the steps covered by the propagation hypothesis.
