# Degree induction with smaller packet pairings

The product tests for a positive presentation use a character relation and constancy of the pairing over copies of each residual label. The second property must remain available when passing from one degree to the next. `PadicCoPrinciples.wordBelow` therefore proves the full smaller-degree conclusions together with `WordPacket` for every smaller parameter. The construction is a conditional reduction for the p-adic induction in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§1.6 and 1.10, especially Hypothesis 1.10.4 and Theorem 1.10.5.

## Where the parabolic comparison enters

`WordDegree` asks for `WordAt` only outside both pure ranges. It allows use of the pure results and the smaller packets. Once the local packets are available at the current index, it also asks for `ParabolicAt`. The proof of `WordPacket.unitary` explains its domain.

* Tempered unitarity comes from the packet result itself.
* A non-tempered parameter has positive degree. On the distinct good locus the earlier global fibre and the second endoscopic character relation give the needed positive forms.
* On the remaining mixed parameters with a positive self-dual presentation, `WordPacket.mixed` already gives unitarity.
* The remaining cases are non-tempered, outside the distinct good locus, and either co-tempered or without a positive self-dual presentation. Here `ParabolicAt` supplies the general linear strings and one of two calculations. `unitary_of_origin` uses `OriginInduction`. `unitary_of_spanning` takes the ordinary induction trace statement and `SpanningInduction`. Both alternatives allow a proper induction with non-self-dual blocks.

## Order of deduction

`wordStep` uses the tempered rows, auxiliary inputs and co-tempered principles to obtain the pure ranges. Applying `PureRange.word` with the smaller packets gives the local character relations in both normalizations and the scalar action. The preceding positivity argument supplies unitarity off the global locus. The `finish` field of `PadicAt` takes the earlier global input, extracts the required fibre identities, obtains unitarity for all parameters, and takes the spectral comparison to finish the degree.

`wordBelow` applies this step by well-founded induction below an arbitrary bound, with `PadicPrior` supplying the earlier and spectral inputs there. `wordThrough` applies the step at an index up to the bound. `wordKey` specializes to one parameter and needs mixed data at that index only for this parameter. Its unitarity implication takes `EarlierAt` and `ParabolicAt`. The underlying pure rows, comparisons and their realizations remain hypotheses.
