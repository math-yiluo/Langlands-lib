# Recovering the mixed extension by normalized induction

`mixedMiddleStructureReduction` proves `MixedMiddleStructureReductionStatement`.
It derives the middle extension used in the proof of AGIKMS Proposition 4.5.2
from the larger nonsplit extension in `MixedMiddleStructureStatement`, assuming
`ArthurRowStatement`. The argument uses only finite length for the induction at
the two half exponents. It obtains the irreducibility of the quotient from the
larger extension.

## Descending a nonsplit extension

Write \(S=\mathrm{low}\), \(P=\mathrm{hat}\), \(T=\mathrm{tgt}\) and
\[
 M=\widehat I_0
   =\mathrm{base}\,|\det|^{-1/2}\times\mathrm{base}\,|\det|^{1/2}.
\]
Let \(J\) denote normalized induction with fixed first factor \(P\) and both
exponents zero. The map \(i=j_0:S\to M\) induces the inclusion in the given
extension after the identification \(\iota:\mathrm{sub}\simeq J(S)\).

`MixedOperators.Middle.descend` treats any exact functor \(J\) on smooth
representations that takes irreducibles to nonzero objects. Since \(S\) is
irreducible, \(i\) is injective or zero. In the latter case \(J(i)\) is zero,
which contradicts injectivity of the given inclusion and \(J(S)\ne 0\).
A retraction \(r\) of \(i\) would give the retraction
\(\iota^{-1}J(r)\) of the given inclusion. This proves nonsplitting.

Take \(Q=M/i(S)\) with quotient map \(q\). Exactness gives a surjection
\(J(q)\) whose kernel is the image of \(J(i)\). This is also the kernel of
the given projection to \(T\), since \(\iota\) is onto. Comparing the two
surjections gives \(J(Q)\simeq T\). The quotient \(Q\) has finite length
because \(M\) does. The lemma `ExactFunctorIrreducibility.isIrreducible_of_obj`
now gives irreducibility of \(Q\) from irreducibility of \(T\), exactness and
nonvanishing on the simple factors.

## The specific induction functor

`blocksFunctor` uses the two blocks and zero twists of `pairModel`. On maps
it puts the identity on the first block and the given map on the second,
with the same twists. Composing with normalized induction gives
`productFunctor`, so the induced map in `descendPair` agrees with `pairMap`
on the specified models.

* `exactProduct` uses `Shahidi.pairSplit` to turn the external tensor maps
  into left tensoring over \(\mathbb C\). Exactness of tensoring and
  `Parabolic.normalizedInductionExactness` give the required exact sequence.
* `survives` uses nontriviality of each irreducible carrier and
  `Derivative.ProductVanishing.nontrivial_normalizedProduct`.
* `halfFinite` uses `halfPair_eq` to express \(M\) as the binary product of
  the two twists. Each twist is irreducible, and binary normalized induction
  preserves finite length.

## Identifying the quotient

The parity of \(X_k\) is preserved by swapping its two special linear factors.
Apply the row existence hypothesis to the singleton \(\operatorname{swap}(X_k)\)
and write \(V\) for the resulting representation. Use `assemblyOfFull` once
for the full correspondence. Relative to this same supercuspidal correspondence,
`HasParameter.rowLabelHead` gives multisegment labels \(A,C\) for \(P,V\).
The label of \(T\) is \(A+C\), by splitting the sum of the swapped row labels
at \(k\) with `Fin.sum_univ_succAbove`.

In `cancel`, multisegment head exhaustion supplies a label \(B\) for \(Q\).
By `pairModelZeroEquiv`, the ordinary product \(P\times Q\) is equivalent to
\(J(Q)\), hence to \(T\). This product is irreducible, so
`irreducibleLanglandsHeadProduct` gives it label \(A+B\). Multisegment head
classification gives \(A+B=A+C\). Cancel \(A\) and apply classification again
to get \(Q\simeq V\). Transporting only the quotient of the nonsplit sequence
by `MixedTransition.Extension.changeModels` leaves the inclusion equal to
\(j_0\) pointwise. The normalized action on the chosen row comes from row
existence. No equivariance condition on \(j_0\) for that action is needed.
