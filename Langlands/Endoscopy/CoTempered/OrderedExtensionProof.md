# Passing the full Levi normalization to the ordered equation

`orderedExtension` proves `OrderedExtensionStatement`. The first assertion,
uniqueness of the three-factor character, is proved directly. The second
reduces the cycle comparison to the chosen normalization on full rational
matches.

First, compose the two occurrence equivalences through the common tuple
space. Corresponding occurrences have equal weights and their models are
both equivalent to the same pullback of the external tensor. Composing one
equivalence with the inverse of the other gives equality of the smooth
irreducible classes and hence equality of the admissible labels. Reindex
the outer finite sum in `Family.full` by this bijection. The inner sums
are then identical. No occurrence is removed in this reindexing.

For the second assertion, unpack `OrderedExtension.Normalized`. Its two
second countability witnesses are the ones `OrderedCycles.Equation` asks
for. Now take any realization and any coordinate map as in
`OrderedCycles.Equation`. The position equivalence of the cycles is
surjective. At each position the given map and the one in
`OrderedExtension.Normalized` read exactly the same entry, so they agree
on every tuple. The other hypotheses of the equation on this map, namely
multiplicativity, preservation of the Haar measures and compatibility with
the action of `R.lift p w`, are not used.

For the two tests, take the representatives of the residual slices
provided by the full quotient charts. To compare these with the
representatives in the equation, apply the ordered orbital comparison
`OrderedOrbitalStatement` twice. Each application also needs a
representative on the other side, and the one at the identity tuple is
used. On the source both scaled raw sums equal the orbital distribution on
the same source slice. The stable sums on the target likewise agree after
multiplication by the chart scale. Cancel the nonzero scale in each
equality. Thus the original pair of Schwartz–Bruhat functions on the cycle
products also gives the raw sums for the chart representatives.

Apply `orderedMatching`, the proof of `OrderedMatchingStatement`, with
these cycle equalities to obtain `Transfer.Matches` on the full test
images. The normalization hypothesis then gives the trace identity for
the realization in `OrderedExtension.Normalized`. The first assertion
replaces its target character by that of the given realization. The left
side is the original `LeviIndex.pointTrace` throughout.
