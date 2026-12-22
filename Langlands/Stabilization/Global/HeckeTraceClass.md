# Trace class on ordinary global Hecke fibres

The global fibre in `HeckeDiscrete` consists of isotypic parts seen at some
admissible level with the prescribed radius and transferred Hecke class.
Its operator compresses the integrated action on the canonical automorphic
quotient to the closed sum of these parts. The trace class input of
`HeckeDiscreteStatement` concerns this **whole** compression.

`HeckeData.toCompactTest` regards a test with trivial central subgroup as
an adelic test in the sense of `NormalizedDiscrete.CompactTest`. It leaves
the function unchanged. The smoothness is part of the Hecke condition.
Compact support modulo the subgroup gives compact support because every
central factor in the support condition is one. The left invariance in
`HasBound` gives the required open subgroup at the finite places.

`HeckeDiscrete.operator_traceClass` proves the trace class input for all
tests and all fibres from `CountedDiscreteSpectrum` for the canonical
right action with trivial split central character. This hypothesis includes
a spectral resolution and a polynomial count on the discrete part at
each compact open finite level. The count itself is assumed. The
conclusion needs neither coverage by joint labels at a particular level
nor finiteness of the set of labels.

## Proof

The underlying result `traceClass_of_countedDiscreteSpectrum` applies to
any set of isotypic parts and any `CompactTest`. It is a specialization of
the estimates in `FixedSpectrum` and `EllipticRows` to one closed invariant
subspace.

1. Choose Euclidean coordinates for the full real character dual. The
   rational character lattice of the smooth connected affine group is
   finitely generated. After extending scalars, duality gives finite
   dimension of the real character dual. A basis provides the coordinates
   for `ordinaryDatum`.
2. Choose a compact open finite level fixing the test on the left. Take
   the spectral resolution at this level. Apply `exists_ellipticRows` to
   the family indexed by `Unit` whose sole member is the closed sum of
   the selected parts. `SelectedTrace.invariant` gives invariance and
   `selectedSpan_le_discretePart` puts the sum inside the space covered
   by the count. Pairwise orthogonality between distinct members is
   vacuous.
3. The ordinary action equals the canonical action and is trivial on the
   lifted height directions. Apply `EllipticRows.traceNormEstimate` with
   the identity intertwiner and take its pointwise trace class conclusion
   at frequency zero. `ordinaryDatum.test_zero` recovers exactly the
   input function. The operator is then the compression of the canonical
   Haar integral.

Finally take the selected set to be `D.parts q t c` and the test to be
the image under `toCompactTest`. This argument does not identify the
proper Levi terms with any part of the compressed operator.
