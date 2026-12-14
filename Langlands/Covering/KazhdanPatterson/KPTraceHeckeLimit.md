# Separation of Hecke characters with limiting multiplicities

`kpTraceFiber χ i₀` indexes the terms on the right whose Hecke characters
agree at every place with those of the selected left index. The condition
`kpTraceHeckeLimit χ i₀ a b` allows a net of pairs of spectral expansions.
For each parameter and every finite Hecke product the two weighted sums
converge to a common value. The coefficient at the selected index tends to
`a`. On the right fibre the coefficients tend pointwise to `b` and are
eventually dominated by a summable function. Any relative normalization of
the two expansions is included in the coefficients.

This is a limiting variant of the argument of `SeparatedFactoredTraceComparison`
for the passage from an auxiliary test to a comparison at the selected places.
`kpTraceHeckeLimit.hasSum` assumes bounded Hecke evaluations, simultaneous
realization of conjugate evaluations and uniqueness of the selected left index
in its fibre. Apply `boundedCharacterTraceComparison` separately at every
parameter. The left sum then reduces to one term. Tannery's theorem passes
the right sum to the limit on the selected fibre alone, giving `HasSum b a`.

`kpTrace_hasSum_copies` expands natural multiplicities by a dependent sum of
finite sets. The sum of norms in each block is the norm of the term with its
multiplicity, so the expanded series is absolutely summable.
`kpTraceHeckeLimit.copies` applies this result when the limiting terms have
the form `m j * (C * b j)` with `C` nonzero. It gives summability of the
repeated terms and the identity with `C` outside the sum. The existence of
the spectral expansions, convergence, and the form of the multiplicities
are hypotheses of this reduction.
