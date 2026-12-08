# Continuation through compact chart coefficients

`MeromorphicFamily.HasEntireCompactContinuationOn` asks for entire scalar continuations of a weighted numerator chart on each fixed compact input. With admissible target blocks, the original chart at a fixed input has a finite interpolation expansion. The identity theorem extends that expansion to the continued coefficients, so the resulting chart lies in the target compact picture and is entire under every algebraic linear functional.

Changing exponents preserves compact pictures and commutes with the compact group. On the fixed picture, conjugating a right derivative by the flat weight gives an affine dependence on the exponents. Thus the compact-group and Lie-algebra intertwining equations are identities of entire scalar coefficients and extend from the open set to all parameters. The continued numerator, paired with the supplied entire denominator, defines a meromorphic family.

`exists_normalizedPresentation_of_compactChartContinuation` extends the cleared normalization identity from the original open set. On each fixed compact input, the identity theorem also identifies the new numerator chart with any entire scalar continuation of the corresponding weighted coefficient. If the denominator is nonzero at the desired point, `normalizedHolomorphicAt_of_compactChartContinuation` gives holomorphy there.
