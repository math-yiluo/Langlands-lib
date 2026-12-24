# The ordinary sum from rows on the inherited Jordan slices

This construction relates the ordinary sum in Arthur, *A stable trace
formula II. Global descent formulas*, §1, (1.4), to the rational rows
in §2, (2.4)–(2.6). It separates the choice of a semisimple lift from
the input concerning unipotent coefficients and orbital measures.

`InvariantSliceRows` gives a global descendant at a bounded rational
representative, the distribution and germ data on its inherited slice,
and complete rows for that term whose raw values are those of the given
raw invariant function. `InvariantSliceRows.sum` uses this input only at
classes of nonzero weight. It takes the image levels and fixed rational
representatives in the quotient, and the supplied bounded lifts in the
source. The rows give `completeRows` directly.

Assume the induced class number and rational component ratio statements.
For all sufficiently large finite sets $S$ containing the archimedean
places, use levels hyperspecial outside $S$ and containing the integral
levels at almost every place. `eventually_exists` applies the bounded
representative theorem at each contributing class. Given the stated
pointwise data at bounded representatives, it produces an invariant sum
with complete rows and identifies each of its terms with a supplied
slice term. When every outer weight vanishes the construction needs no
choice of a contributing class.

`InvariantSum.levels_eq_image` follows from surjectivity on indices.
`weight_eq_image` then uses conjugacy invariance of the weight to allow
any representatives of the rational classes. Finally, for an admissible
elliptic label, `InvariantSliceRows.descent` assumes the raw projection,
the rational component ratio statement, hyperspeciality and the invariant
descent comparison. Applying the comparison through the complete rows
and rewriting the weights gives finite support and the formula for any
such choice of outer representatives. The inner terms remain those of
the chosen slices.
