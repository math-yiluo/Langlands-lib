# From the real central lattice to complex twist parameters

`SplitMatrices.Spans` states that the differentials of the split central
cocharacters span the analytic split part over \(\mathbb R\).
`twistMap` gives the complex linear form of the finite combination map
`SplitMatrices.twist` in `ArchimedeanLevelGrading`.

Under `Spans`, `Spans.twist_surjective` proves that every element of
the complex dual is such a twist for any nonzero field exponent. First,
induction on the real span puts the normalized trace twist of each split
vector in the complex range. For a real linear form \(f\), take the
trace dual of \(\delta f\) with \(\delta\) the diagonal scale. The
reciprocal scale in the trace twist cancels this factor, giving the
complexification of \(f\). Finally, apply this result to the real and
imaginary parts of the desired parameter and combine them with
coefficients \(1\) and \(i\).

This argument requires only spanning. Relations among the cocharacters
are allowed, so the coefficients of a parameter need not be unique.
