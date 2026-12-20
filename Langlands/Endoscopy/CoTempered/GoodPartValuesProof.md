# Proof of the comparison of the marked character values

`goodPartValues` proves [GoodPartValuesStatement](GoodPartValues.md) for a common trace catalog. It compares the two values separately in the notation of [StarRealization](StarRealization.md).

## The inserted and residual blocks

Equality of the GL block labels identifies the Arthur lengths. The good-type tests agree. If the inserted block has good type, `inserts` identifies the two ambient generators by their labels. For the other type the component is zero and the character value is one.

At odd length $b$, the good-type case also gives a block in the tempered residual parameter whose trace is that of $\delta$. To identify its label in the two realizations, `tensor_trace` reindexes the diagonal sum of the GL matrix by the two tensor indices. With the Arthur argument set to the identity the diagonal entries of the Arthur matrix are all one. This gives $b$ times the trace of $\delta$. The same calculation works for every Arthur argument when $b=1$.

For each residual Weil element, `back` uses the common closure coordinates to choose an ambient element mapping to the same ground Weil element. Thus `recover` expresses $b$ times the trace of the residual block as the trace of the GL block at that ambient element and Arthur argument one. The catalog identifies the two latter traces. Canceling $b>0$ and using the reverse implication of the catalog identifies the residual labels. The residual pairing hypothesis now applies. At odd length and other type, `oddOther` makes both denominator values one.

## Germs and the endpoint

The two sides prescribe the same value for the analytic extension, by the ambient comparison and, at odd length, the residual comparison. An eventual equality on the punctured neighborhood transfers each witness for the extension to the other quotient.

At length one the trace calculation for arbitrary Arthur argument identifies the ambient and residual labels directly in the good-type case. If the quotient germ equals one, the constant function one extends it since every character value is a unit.

Finally, when the inducing degree is zero the two tensor representations have degree zero. Their matrices agree by extensionality over the empty index type. The [punctured nonvanishing of the normalized gamma factor](../Parameter/TemperedProduct.md) then makes the quotient germ one. Equality of the members and heterogeneous equality of the indices identify the two character values, giving the equation without a parabolic presentation.
