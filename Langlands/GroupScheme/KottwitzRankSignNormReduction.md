# From stable isometry to the local rank-sign comparison

`kottwitzRankSignNormReduction` proves `KottwitzRankSignNormReductionStatement`.
Its premise supplies a stable isometry of the two filled Killing diagonals
in the non-quasi-split case. The proof derives both the determinant
square-class comparison and the Hasse-sign identity from this one premise.

First, `NormStabilization.invariants` treats equal-length diagonals over
a characteristic-zero nonarchimedean local field $K$. Pass to the small
field $L$ obtained by `Shrink` with its transported topology and valuation.
The field equivalence induces an additive homeomorphism on coordinate
spaces. Pulling a character of $L$ back to $K$ and evaluating it on a
filled diagonal is the same as composing the character of the transported
form with this homeomorphism. The transported form is diagonal with unit
weights, hence gives a character of second degree.

For every character of $L$, `NormStabilization.weilIndex_eq` and invariance
under additive homeomorphisms give the relative sign $(-1)^k$ for the
transported pair. `compare_weil_diagonal` now gives equality of determinant
classes and the product of the Hasse invariants. Map the square witness
back to $K$ by the inverse field equivalence. For the Hasse products,
interchange the order of the finite products and use `normSign_equiv`
and `normSign_eq_hilbertSymbol` on each pair.

For quasi-split $G$, `QuasiSplitInnerForm.nonempty_iso_of_quasiSplit`
allows the same Killing diagonal on both sides. The determinant witness
is $1$ and both the rank sign and the square of the Hasse sign are $1$.
Otherwise use the given stabilization. Writing the rank difference as
$k+2z$ identifies its sign with $(-1)^k$, as required.
