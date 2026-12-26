# From the path product to the three individual operators

`padicArrowProduct` proves `PadicArrowProductStatement`, the conditional individual-operator formula for the p-adic case of AGIKMS, Proposition 1.7.2.

The `ClassicalFold.Form` lemmas verify the required diagram hypotheses for the classical levels. The split levels have trivial action and the unitary levels have negative reversal. For the even orthogonal levels the square class selects the trivial action or last sign change. Passing to the full group changes only the component flag.

`PadicClassical.Parameter.arrows` first identifies the three factors of a path parameter with `PadicClassical.arrow`. Substitute its splitting and family of pairs, then use `relativeInversions`. The first and direct products have exactly their defining factors. For the second product the translated epsilon function is the epsilon value on the translated pair by definition. Each label in the middle inversion set is positive in the middle Levi. The shape equality of `relativeInversions` thus identifies the translated rank-one factor with its middle-Levi counterpart, term by term.

Apply `padicMatrixPaths` to the matrix model and take the realizations for the given relative elements. By definitional proof irrelevance, the subpairs built from the stability proof that `padicMatrixPaths` supplies are the ones in the statement. Invoke the assumed `ModelProduct` with these paths, the specified lifts, the GL occurrences and the two same-Levi identities. Rewrite the three multipliers by `Parameter.arrows`. The final cast and the order of composition are unchanged.
