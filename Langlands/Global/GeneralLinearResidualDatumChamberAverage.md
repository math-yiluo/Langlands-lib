# Levi averages on the full chamber

`DatumGramContour.HasChamberAverage` requires a single real threshold
$A$ for all Weyl indices. Whenever $\Re(s_i-s_j)>A$ for all $i<j$,
the coefficient at each index must equal the corresponding `leviAverage`
at `datumBlockParameter` of $s$. All block coordinates vary independently.
This gives an open set on which to compare meromorphic continuations.

`HasInitialInversionProducts.chamber` constructs an inversion continuation
with this property from the initial products on the centred planes. It uses
a positive block count, compactness of the additive adelic quotient, inducing
data trivial on the split centres and a cuspidal datum section.

The proof derives the extension from two invariances.

* `exists_datumPermutationOperator_gap_congr` uses induction on inversion
  count. Remove an adjacent descent and use `exists_datumAdjacentCocycle`
  at both parameters. The shorter operators agree by induction. Convergence
  of that operator places its output in the automorphic space for the
  permuted shape, where the adjacent operator depends only on one gap.
  Equality of the operators gives equality of the compact integrals.
* `inversionProductSpan.gap_congr` proves invariance on each product
  generator and extends it to the span by linearity.

Take a common upper bound for the finitely many thresholds and the bound
from `exists_inversionNumerator_of_gapClearing`. Subtract the means of the
real and imaginary coordinates weighted by the block sizes. This keeps
every gap fixed and brings both functions to the centred planes where the
initial product identity applies. Restriction back to these planes gives
the required `IsInversionContinuation` for the same coefficients.
