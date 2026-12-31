# Detecting inducing labels at a single compact open level

This is a derived criterion for the [coherent general linear labels](ProperHeadLabels.md) used with the inducing blocks in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin §§1.5, 1.6 and 1.10. The local argument applies to any two admissible irreducible classes on the same `LocalGroup`.

## A level for the reference class

For the reference class $d$, a `DetectingLevel` consists of a compact open subgroup $K$ with $V_d^K\ne 0$. One exists by smoothness and the existence of compact open subgroups fixing a given vector. `levelTrace` takes the trace of the corner action on $V_d^K$. By `levelTrace_theta` it is also the distribution character evaluated on the underlying test function.

Suppose these traces agree throughout the corner for $d$ and $d'$. At the unit the trace is the dimension of the fixed space, so $V_{d'}^K\ne 0$ as well. Both spaces are simple modules over the corner. Applying `CharacterSeparation.nonempty_linearEquiv_of_trace_eq` gives a module isomorphism. A nonzero fixed vector and its image have the same annihilator in the corner. The corner determination theorem lifts this to equivalence of the representations, which proves `irr_eq_of_levelTrace`.

## Double cosets

For $x$ in the group, `joint` records both traces on $1_{KxK}/\mu(K)$. `Samples` chooses points whose joint values form a basis for the span of all such pairs. This takes at most two points. If their coordinates agree, the whole span lies in the kernel of the difference of the two projections. Since the double-coset elements span the corner, the two corner traces agree. Conversely equal classes give agreement for every sample. The subgroup may be fixed from $d$ alone, while the choice of points can depend on both classes.

Under supercuspidal determinant compatibility, `HeadSamples` uses the pulled-back matrix head as the reference for each block. `headSamples_nonempty` constructs these families, and `HeadSamples.coherent_iff` applies the preceding equivalence and the uniqueness criterion for coherent labels. Thus for a given assignment the coherence hypothesis of `LocalSystem.proper_matrix_samples` can be supplied by the double-coset comparisons. The bound is per block and does not bound the number of blocks.
