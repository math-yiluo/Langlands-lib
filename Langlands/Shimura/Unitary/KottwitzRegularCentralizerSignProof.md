# Unit signs for regular centralizers

The matching condition away from \(p\) in Kottwitz, *Inventiones
Mathematicae* **108** (1992), §5, identifies each away component with the
rational entry up to conjugacy over the algebraic closure of the local
field. For a regular rational entry, this implies that the matching
away centralizer is commutative and its finite-place sign is one.

`rationalCentralizer_isCommMonObj` passes to a matrix splitting chart.
The reduced characteristic polynomial becomes the separable matrix
characteristic polynomial, so the two elements of the commutant
commute in the chart and therefore in the rational algebra. Flat scalar
extension preserves this commutativity on the unit centralizer.
The affine point description of the rational group scheme identifies
the rational centralizer on every affine test with a subgroup of
these commuting units and the scalar multiplier. Commutativity of
the group scheme follows by evaluating on the two projections of its
affine square.

`awayCentralizerModel_isCommMonObj` compares the two subgroup functors
after extension to the algebraic closure of the completion. Conjugation
identifies their representatives there, and faithfully flat base change
reflects commutativity. `regularAwayCentralizerSigns` uses
`FiniteCentralizerSignData.sign_eq_one_of_commutative` to prove
`RegularAwayCentralizerSignsStatement`. `commutativeCentralizerSign`
combines this calculation with the commutative sign calculation and the
unit-sign identities for the two local orbital sums.
