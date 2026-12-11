# Normalized face sampling on compact translate spaces

`normalizedFaceSample` applies a finite weighted sum of shifted split
evaluations to a function in a compact translate space. The left and right
compact actions of the zero Levi commute with this map because its split
factors centralize the zero Levi.

`NormalizedFaceSampleConvergenceStatement` chooses one finite set of shifts and
weights from the neutral exponents. At a fixed zero Levi element, any linear
functional with the extracted values on compact translates is the pointwise
limit of the samples. The shifts and weights work for each expansion with the
specified neutral frequencies. The proof checks convergence on a basis of
compact translates and uses linearity to extend it to the whole space.

The construction realizes the extraction of coefficients in the face
expansion in Langlands, *On the classification of irreducible representations
of real algebraic groups*, §4, equations (4.3)–(4.5).
