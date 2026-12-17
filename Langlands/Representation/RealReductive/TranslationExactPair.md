# Translating the exact sequence of a two-term Hilbert sum

`GKModule.HasShortExactSequence X Y Z` means that there are maps
\(0\to X\xrightarrow{f} Y\xrightarrow{g} Z\to 0\) commuting with both
the compact and Lie algebra actions, with \(f\) injective, \(g\) surjective
and \(\mathrm{im}(f)=\ker(g)\). The three modules may lie in different
universes. This form of exactness allows the use of different Hilbert
models for the three terms after translation.

* `HasShortExactSequence.of_equivalent` conjugates the two arrows by the
  given module equivalences. The middle equivalence carries the original
  image and kernel onto the new image and kernel.
* `HasShortExactSequence.translation` applies `GKModule.isShortExact_translation`
  to the witnessing maps. Here the three initial modules are admissible and
  in a common universe, the group is of inner type and the tensor factor
  is finite dimensional. All three translations use the same factor and
  generalized central character.
* `RealReductiveGroup.IsAdjacentLimitSum.hasShortExactSequence` starts
  with an orthogonal sum of two irreducible Hilbert representations. The
  surjective sum spans, so `isPairModuleDirectSum_of_orthogonal` gives the
  corresponding algebraic direct sum on Harish-Chandra modules. The
  biproduct equations give a split injection of the first term and a
  split surjection onto the second. Their composite is zero, and the
  identity expressed as the sum of the two projections shows every
  element killed by the second projection belongs to the first image.

These are formal consequences of the direct sum construction and exactness
of translation. They do not require distinct summands.
