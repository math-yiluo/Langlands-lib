# Measure data at a bounded semisimple lift

Fix a bounded representative $p$ in the rational fibre of Arthur, *A stable
trace formula II. Global descent formulas*, §1, pp. 12–13, (1.4)–(1.5).
Use the Jordan slice at its lift with the inherited central character.
`InvariantSliceData.MeasuredSlice` records the descendant levels with the
intersection at $p.g$, hyperspeciality outside $S$, finite representative
data, and orbital measures and ratios for the rational unipotent classes.

The raw coefficients on the two groups are inputs. `comparison` requires
the raw Jordan formula with compatible measures from Arthur, *A stable trace
formula I. General expansions*, §2, pp. 27–30, (2.4). In `RawComparison` the
measure change $z$ divides the descendant scalar, and the stabilizer order
occurs in the denominator. `projection` requires the central projection
(2.6) at the relevant descendant labels via `ThroughQuotient`. For each
normalization of the pure rows we require pointwise invariance with transport
of quotient measures on conjugate rows and local transportability.

`sliceRows` assumes the rational component ratio, unipotent boundedness and
outside-level statements, the rational unipotent ratio, unipotent central
projection and class statements, and elliptic support for the descendant.
It uses the archimedean inclusion in $S$, hyperspeciality of the ambient
levels on the given component, containment of integral levels almost
everywhere and triviality of the central character on bounded subgroups
outside $S$. The construction preserves the descendant levels when truncating
the conjugator, normalizes rows with the inherited character and uses the
permutation induced by rational conjugation to obtain row transport.
`indexedRows` then gives complete rows realized by the ambient raw function.
`sliceRows_term` identifies the term of the result with the original one
by reduction. These constructions are conditional on the stated raw,
local and global inputs.
