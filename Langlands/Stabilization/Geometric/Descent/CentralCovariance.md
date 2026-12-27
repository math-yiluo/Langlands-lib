# Translation by a bounded rational central point

The central case of Corollary 2.2 in Arthur, *A stable trace formula
II. Global descent formulas*, §2, pp. 25–28, calls for comparing
coefficients at translated unipotent labels. This module gives a
conditional covariance result for the full elliptic recursion of
*A stable trace formula I. General expansions*, §7, (7.3)–(7.5).

`CentralShift` uses a rational point of the global centre bounded outside
the given place set. Its map on tests is \(f_z(x)=f(zx)\), and its map
on labels is in the inverse direction, so evaluating the new label on
\(f_z\) gives the old evaluation on \(f\). `CentralTransfers` specifies
the basis permutations, local variation, constancy of the Weyl tuple
on each part and matching hypotheses. For each proper representative
an auxiliary shift must take a matching admissible test to a match of
the translated test. This is a hypothesis about the actual matching
relation, motivated by the translation identity of II, p. 23.
`InvariantForms` asks for invariance of the original invariant elliptic
form on admissible tests at each shift.

Given these data and a solution of the coefficient system with its
support inputs, `invariant_block` extracts equality of the corresponding
invariant distributions by local variation. The same argument applied to
equal proper forms gives `proper_block`. Subtraction and expansion in
the extended basis give `residual`.

`auxiliary` reindexes the stable labels by the permutation induced
on that subset by preservation of the stably null tests. If a row
evaluates to zero then so does the translated row. Otherwise the two
admissible tests force admissibility of both rows. This accounts for
extension by zero in the smaller sum. `proper` uses this comparison on
each proper auxiliary by induction on derived dimension with quasi-split
groups first. The proper weights are unchanged since each representative
is kept fixed.

`endoscopic` extracts the ordinary coefficients from the proper form
in the non-quasi-split case and from the invariant form in the
quasi-split case. `stable` extracts the residual on all admissible
extended labels in the quasi-split case. No support assertion of Global
Theorem 1 is needed. Construction of the translations and verification
of the invariant form and matching hypotheses are separate questions.
