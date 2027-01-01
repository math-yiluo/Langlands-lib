# Unipotent source fibres

This is a sufficient criterion for the coefficient and transfer comparison
at one rational class in the summation of James Arthur, *A stable trace
formula II. Global descent formulas*, §6 (6.6)–(6.9), pp. 79–82. It
uses the source occurrences from the recursion of *A stable trace formula
I. General expansions*, (7.3), p. 94. The criterion treats the case of
equal transfer contributions within each fibre.

`Labels` presents the coefficient at each parameter and unipotent index
$(j,u)$ by a stable admissible elliptic label in the unipotent part.
`Correspondence` maps the full proper and residual source indices to
optional pairs $(j,u)$, with at least one preimage for every pair. It
requires compatible dual data as in `WeightMatch` and a relation on
stable labels as in `StableLeviLabel.Related`. These hypotheses concern
the indices before restriction to the finite support.

For a source mapped to $(j,u)$, paired tests and the coefficient recursion
give equality of stable coefficients. The dual comparison gives equality
of the weights. Thus every retained row over this pair has the same
weighted coefficient. The range of `UnipotentSource.index` is exactly
the support of the source stable coefficients under elliptic comparison
for the descendant. Consequently there are two cases.

* If the stable coefficient vanishes, `rows_eq_empty` shows that the
  finite row set over the pair is empty.
* Otherwise `rowsEquiv` identifies that row set with the entire fibre of
  the correspondence. In particular, the fibre is finite and nonempty,
  even though the definition imposes no global finiteness on source
  indices. Distinct proper preimages of one extended label remain distinct.

`normalized` sums the weighted coefficients after division by the fibre
cardinality. In the second case the count cancels that denominator. In
the first case the sum and target coefficient both vanish. The use of
`Nat.card` therefore requires no finiteness assertion for discarded fibres.

`Transfer` asks for zero transfer outside the assigned indices and for
each matched transfer value to be the phase times the two transfer
factors divided by the fibre order. `assignment` uses these identities
and `normalized` to construct `Parameter.RationalTerm.Assignment` on the
finite row set. The existence of the correspondence and the transfer
identities are separate hypotheses.
