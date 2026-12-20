# Transport of the row quotient maps under the pinned twist

`Langlands.Endoscopy.TwistedGL.pinnedRows` proves `PinnedRowsStatement`.
This is the compatibility of the second column in the proof of AGIKMS,
Theorem 3.4.2, pp. 71–74, with pinned pullback, using the rows of §3.3.
The argument below derives the compatibility from the evaluation formulas
for pinned pullback and induction in stages. It works for arbitrary row
intertwiners at zero outer parameter.

## Indices and inducing data

Write \(\bar i\) for reversal in a finite ordered list and \(\theta\) for
the pinned twist in the relevant rank. For a reversed row \(i\), the
original row is \(\bar i\), so the inner reversal at \(i\) uses the length
of row \(\bar i\). The total length is unchanged by reindexing the sum of
these lengths. `thetaFlatIndex` converts a position in the new flattened
list to its pair \((i,j)\), reverses both coordinates, and finds the position
of \((\bar i,\bar j)\) in the original list. This composite is strictly
decreasing by the lexicographic description of the flattening order.
Following it by reversal and the length identification gives a strictly
increasing self-map of a finite ordinal, hence the identity.

Reading off block sizes proves `thetaFlatShape`. Reading off the pullbacks
of \(\delta_{\bar i,\bar j}\) proves `thetaFlatBlocks` after the shape
identification. The new offset is \(-v_{\bar i,\bar j}\), and embedding
it into \(\mathbb C\) commutes with negation. Thus `thetaFlatParameter`
identifies the flattened parameter with the negative of the reversed one.
Both the index reversal and the negation reverse inequalities, so strict
decrease within each row is preserved. Irreducibility, admissibility and
temperedness of the entries pass to the new entries by pullback along the
continuous group automorphism \(\theta\) (`thetaTempered`).

## Determining the row maps

Let \(Y_i\) be the original real twisted product and \(Y_i^\theta\) the
product for the new data. `pinnedRowEquiv` constructs an equivalence
\(U_i\) from the pullback of \(Y_{\bar i}\) to \(Y_i^\theta\). It uses
`yEquiv` to pass to complex-parameter induction, applies `pinnedPullback`,
identifies the parameters, and returns by the inverse `yEquiv`. In the
section model `pinnedRowEquiv_eval` gives
\[
 (U_i x)(g)=\operatorname{rev}_{\otimes}\bigl(x(\theta(g))\bigr),
\]
where \(\operatorname{rev}_{\otimes}\) reverses the tensor factors.
Section extensionality forces the witness in `IsPinnedRows` to be \(U_i x\).
Consequently `isPinnedRows_iff` reduces the condition to
\[
 q_i^\theta(U_i x)=q_{\bar i}(x).
\]
The underlying map of \(q_{\bar i}\) intertwines the pulled-back actions.
Composing it with \(U_i^{-1}\) gives the required map and the displayed
equality determines it uniquely. Applying \(U_i\) to a preimage transports
surjectivity. For `thetaUnitary`, choose quotient maps from the original
quotient hypotheses and transport them this way. Each target remains
irreducible under pullback by the automorphism, and its invariant positive
definite form remains invariant for the pulled-back action.

## Comparing the projections

Write \(E\) for `refinementSourceEquiv` from induction of the rows at
outer parameter zero to induction of all the entries, and \(E^\theta\)
for its counterpart on the new data. For an outer section \(f\),
`outerSection` pulls it back at the coarse level, identifies the twisted
zero parameter with zero, then applies the induced block map for the
\(U_i\). Denote the result by \(f'\). To compare two linear maps on the
values \(f'(g)\) and \(f(\theta(g))\), it suffices to compare their values
on the corresponding tensors
\[
 \bigotimes_i U_i x_{\bar i}\qquad\text{and}\qquad\bigotimes_i x_i.
\]
This follows by tensor extensionality from the evaluation of the coarse
pullback and the induced block map. `sectionComparison` makes two uses
of this fact for the same section \(f'\).

1. `refinementSourceEquiv_eval` computes the value of \(Ef\) by evaluating
   the rows at the identity and flattening their coefficient tensors.
   Since \(\theta(1)=1\), applying \(U_i\) reverses the tensor at this
   evaluation. `reverseTensor` identifies flattening after the two
   reversals with reversal after flattening, including the cast along
   `thetaFlatShape` and `thetaFlatBlocks`. It precomposes both linear maps
   with the surjective tensor regrouping equivalence for pairs of indices.
   On a pure tensor indexed by pairs, the equality of entries is exactly
   `thetaFlatIndex`. This proves the coefficient comparison
   `coefficient_twist` for the first pair of linear maps.
2. For the second pair, apply the tensor product of the row maps.
   `quotient_twist` uses \(q_i^\theta U_i=q_{\bar i}\) in every factor,
   giving the reversal of the original quotient tensor.

Now take any pinned pullbacks \(P\) on the flattened induction and \(Q\)
on the quotient induction. Every input to the transported map is
\(P(Ef)\) by surjectivity of the two equivalences. The first comparison
identifies \(E^\theta f'\) with this input after the cast of the inducing
data (`refinedInput`). On \(Ef\), `fromRows` cancels \(E\) and applies
the tensor of the row maps pointwise (`fromRows_eval`). The second
comparison therefore identifies the output on \(E^\theta f'\) with
\(Q(\mathrm{fromRows}(Ef))\) by evaluation at every group element.
`maps_heq` removes the identifications of the source data and the target
zero parameter and applies extensionality. This gives precisely the
heterogeneous equality in `PinnedRowProjection`, independently of the
surjectivity, temperedness, order and unitarity implications.
