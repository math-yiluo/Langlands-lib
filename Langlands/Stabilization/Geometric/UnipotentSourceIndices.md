# Stable sources before taking support

The stable coefficients in J. Arthur, *A stable trace formula I. General
expansions*, §7, (7.3)–(7.4), occur again after rearranging the enlarged
Levi sums in §10, pp. 139–140. The following construction for
`UnipotentProducts` separates the choice of a stable index from the
proof that its coefficient is nonzero. This permits a comparison of
stable labels before either label is used in a finite sum.

At an enlargement `Y` and part `q`, `Enlargement.SourceIndex` has two
kinds of indices.

* A proper index is a representative, a stable auxiliary basis index
  and its transfer image in the specified part. The pair must lie in
  `lowerEll` and the auxiliary index must be admissible.
* A residual index belongs to the quasi-split group itself. It must be
  unipotent in the stable elliptic set and admissible.

In both cases the target index must be a product at the original and
added places. Two proper indices with distinct sources remain distinct
even when they have the same image.

`indexLabel` uses the smaller coefficient families at the enlarged level.
`realizeIndex` turns nonvanishing of its stable coefficient into membership
in the support defining a product summand. In the proper case `Uses`
and admissibility identify the stable coefficient with the value of
`lowerFibre`. In the residual case the stable coefficient is the
residual coordinate by definition. The resulting summand has a stable
source. Conversely `readIndex` recovers an index from a summand with a
stable source, using `admissible_residual` and the Hecke trace hypothesis
for a nonzero residual coordinate.

`StableLevel.Sources` applies these constructions in the full group and
each proper Levi. Reading a realized term gives the original index,
which proves injectivity even without a stability assumption on the
other summands. The residual indices give precisely the distinguished
realizations. If every term has a stable source, `equiv` identifies
the nonzero part of the source indices with all the product terms.
The inverse uses `Sources.coeff` and nonvanishing on the finite support.
The two composites are identities by cases on the Levi and kind of
source. No finiteness assumption is made on the unrestricted indices.
