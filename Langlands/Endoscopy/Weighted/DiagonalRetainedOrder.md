# A uniform discriminant bound at the retained place

The order `retainedOrder` is the valuation of the ambient discriminant on the first quotient chart after expansion at the marked branch. If the tuple represents a parameter with toral representative $Y$, the discriminant polynomial evaluated in these coordinates equals the product of the root values of $Y$. Thus `retainedOrder_eq` follows by commuting evaluation with the chart map.

A root depth $n$ means that each of the root values has valuation strictly less than $n$. For any subset of the finite root system the product has valuation at most its cardinality times $n$, by induction using additivity of the valuation. The weak inequality includes the empty root system. In particular for $n\le N$, `retainedOrder_le` bounds the marked order by $|I|N$, where $I$ indexes the ambient roots.

This bound applies uniformly in the unramified descent construction. If $Y$ matches a lower vector $X$ at depth $n$, the root valuations after pullback equal the original root valuations by `ToralMatch.root_eq`. The equivalence of integral valuation thresholds over the unramified extension then gives the same root depth for $Y$ by `ToralMatch.upperDepth`.
