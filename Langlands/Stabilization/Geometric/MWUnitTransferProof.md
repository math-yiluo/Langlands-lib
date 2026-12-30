# Extending matching rows in the ordinary restriction

`Langlands.Stabilization.mwUnitTransfer` proves
[`MWUnitTransferStatement`](MWUnitTransfer.md). Given a
`RestrictionFromUnits` for \(V\subseteq W\) and `ProperTransfers.Matches`
at \(W\), it constructs an `OrdinaryRestriction` for the same class,
finite set of parts and tests. The two local hypotheses model extension
by units and vanishing for a newly ramified datum as in Arthur,
*A stable trace formula I. General expansions*, §8, pp. 107–108,
the definition before Corollary 8.2 and (8.3)
(`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`).
The proof takes the local row identities as hypotheses and works for
any added tests satisfying them.

## Factoring the rows

Let \(I\subseteq J\) be finite sets of indices, \(L_i\) a complex linear
form on the local space at each \(i\in J\), and \(T_a\) the transition
adjoining the factors \(a_i\). For any tensor \(x\) at \(I\),
`product_transition` gives
\[
  \left(\bigotimes_{i\in J} L_i\right)(T_a x)
   = \left(\bigotimes_{i\in I} L_i\right)(x)
      \prod_{i\in J\setminus I} L_i(a_i).
\]
On a scalar multiple of a pure tensor, `splitIndex` partitions the
product into the old and added indices. On these two subsets `extend`
returns the original and added factors respectively. Linearity and
distributivity give the addition step of tensor induction. The formula
also covers \(I=J\), when the added product is one.

Fix a tuple of strongly regular rows at \(J\). `add_matches` uses the
formula for the target orbital forms and for the source transfer rows.
The given match at \(I\), evaluated on the restricted tuple, identifies
the two original evaluations. Each local match identifies the
corresponding added factors, so the extended tests match at \(J\).

In `zero_match`, one added source factor matches zero. For any tuple,
the source row on that factor equals the target orbital form evaluated
at zero, hence vanishes. This makes the entire source product zero,
without any matching hypothesis at the other indices.

## Passing to the auxiliary tests

For a realized entry take \(I=\mathrm{blocks}(V)\) and
\(J=\mathrm{blocks}(W)\). In both cases `R.good` places the exceptional
set in \(W\), which turns the matching equations at \(J\) into
`IsTransferAt`. Only the row equations are needed at \(I\).
`WithUnits.matches` uses the given source restriction and the equality
of the chosen auxiliary test with the extended target restriction
modulo the stable kernel. `WithZero.matches` uses zero as the entire
target tensor, whose restriction is zero. Since `RealizedTransfer.auxiliary`
retains the realized matching relation, the two constructors give
`UnitLift.matches`.

Finally `mwUnitTransfer` keeps the invariant and lower expansions, the
injection \(\sigma\), its weight identity and the linear extensions.
For each old index it applies `UnitLift.matches` to the prescribed
extension of `lowerTest`. For \(e\) outside the image of \(\sigma\),
`UnitLift.matches` gives a match of \(t\) with zero. If the auxiliary
index \(d\) has image `some δ`, `MatchesBasis` identifies the parent
endoscopic evaluation at \(\delta\) on \(t\) with the auxiliary
evaluation at \(d\) on zero. Linearity gives the `ramified` field.
