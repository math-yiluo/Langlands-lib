# Hecke word identities with a removable auxiliary place

`KPTraceCoverData.auxiliaryWordOperators` proves
`AuxiliaryWordOperatorsStatement`. Fix a finite set $S_0$ of finite places
and use the standard linear letters and the indicated covering Hecke
corner elements outside $S_0$. Assume `RealizesTensor`, tame unit transfer,
central cutoffs, the specified measures and embeddings, and the continuity
of their actions. In particular the Haar measure on the linear norm-one
group is the pushforward of the Haar measure on the split quotient.

`AuxiliaryConditions` gives two places $v,k\in S_0$. The linear powers
and covering projections at $k$ must be regular semisimple on the nonzero
sets. The factors at $v$ come from an integral pair with fixed scales
satisfying `SelectedAt` after every removal. `AuxiliaryRegularity` includes
a supercuspidal pair at some place distinct from $v$.
For every ordered word, assume `MatchedOutside` for the inserted factors.
This requires `MatchedTensor` for some finite set containing the finite
places of $S_0$, and allows that set to vary with the word.

Then there are a `kpTraceLinearOperator` and a `kpTraceTensorOperator` for
the original averaged tests. For every word and every real parameter the
linear word trace equals the trace of the corresponding discrete covering
word composed with the covering operator.

The proof follows the operator construction of
`RealizesTensor.exists_wordOperators`. The empty word gives the tensor
factor conditions, so `kpTraceLinearRegularity.word` and
`RealizesTensor.exists_coverOperator` give the operators. For a fixed word,
`kpTraceCoverInsert.trace` and the linear operator construction give the
inserted traces. No letter changes either of the factors at $v$ or $k$.
To apply `uncutComparison` one also needs trace existence for every
variation at $v$. Use `varyFactors` and `auxiliaryRegularity` to repeat
the operator construction on the varied tensors and then insert the word.
The identity `kpTraceInsertWordAt.update` moves the variation through the
word, giving exactly the required existence statements. The resulting
comparison concerns the original two operators simultaneously for all words.
