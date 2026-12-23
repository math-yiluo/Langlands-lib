# Subtracting the complementary cell diagonal on the cover

`kpCoverWordCell` proves `KPCoverWordCellStatement`. The quotient measure
$β$ is Haar by its projection property. Transporting its product with
the split Haar measure $α$ back through the splitting is again Haar.
Comparison with the full covering Haar measure therefore gives a positive
real scalar $c$.

For any continuous compactly supported covering kernel $k$, the lemma
`normalized_action` applies `kpTraceSplitOperator` to the isometric
quotient action. It gives one bounded operator $J$ with two formulas.
It integrates the normalized split average of $k$ against the quotient
action. By `kpTraceSplitOperator.full`, it is also $(c/n) I(k)$ for the
full integrated action $I$. In the second formula the quotient component
of the splitting acts by the original right translation. No factorization
of $k$ is needed for this change of measure.

Now take the factored anti-genuine kernel in the statement. For any
outside word with operator $B$, `kpLabelConvolutionWord` gives a continuous
compactly supported inserted kernel $k'$ satisfying $B I(k)x=I(k')x$.
Using the second formula twice, $BJ$ is the normalized operator for $k'$,
since $B$ is complex linear. Its first formula now identifies the kernel
on the quotient by split scalars. The same Haar scalar applies to all
words, including the empty word.

By hypothesis $J$ is trace class on genuine discrete input. Left
multiplication by $B$ preserves this property. Apply
`CoverPeriodModel.cellRemainder_tendsto` to the normalized split average
of $k'$ and the given compact windows. Subtracting the cell integral on
the orthogonal complement leaves the trace of $BJ$ precomposed with the
genuine discrete projection in the limit.
