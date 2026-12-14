# Hilbert–Schmidt operators with smooth cuspidal image

`isHilbertSchmidt_of_bounded_representatives` applies to a bounded linear
operator from a complex Hilbert space to $L^2$ of a finite Borel measure
positive on nonempty open sets. Suppose each output vector has a bounded
continuous representative. Then the operator is Hilbert–Schmidt.

Indeed, the natural continuous inclusion $j$ of bounded continuous functions
into $L^2$ is injective by full support. Choosing the representative of each
output defines a linear lift of the operator $T$. Its graph is the closed set
of pairs $(x,f)$ satisfying $Tx=jf$. By the closed graph theorem the lift is
bounded for the supremum norm. Composing with point evaluations now supplies
uniformly bounded functionals representing $T$, so `hilbertSchmidtUniformEvaluation`
applies. In particular, the hypothesis allows the bound for a representative
to depend on the input vector.

For a finite central cover of an adelic group with rational splitting,
`HasSmoothCuspidalImage` asks for continuous representatives on a space $X$
whose pullbacks to the cover are smooth and cuspidal along the full index
of a standard parabolic family. Each pullback has a nonnegative height
exponent valid for all its archimedean directional derivative words. The
exponent and the finite level can depend on the vector.

`exists_cuspidalImage_hilbertSchmidt` assumes the group is connected reductive,
the matrix representation has positive rank, and the map to $X$ is invariant
under lifted rational left translation and surjective on the norm-one fibre.
Use `coverNormOneCuspidalFamilyRapidDecay` to choose the parabolic family,
radical lifts and norm-one representatives. Applied to a singleton family at
decay order zero, it bounds each pullback on those representatives. Rational
invariance and surjectivity give a bound on all of $X$. This verifies the
bounded representative criterion for any operator with the specified image.
