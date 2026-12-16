# Inserting a stationary singleton

The stationary term in the contour argument of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §III.6, pp. 662–664, allows the singleton to occur at any gap of the remaining ordered list. This module derives the corresponding chart and marked list from `HeightIntervalChart` and `markInsertion`.

`reindex e` pulls lengths and ranks back along the permutation from new indices to old indices. It uses the inverse of the induced equivalence on dependent pairs to retain the slots of each interval in order. `slots_reindex` gives the resulting slot equation, which implies that `HasDatumLabels` is preserved with labels pulled back along `e`.

For positions $j\leq l$, `insertionPerm` returns $j$ at $l$, returns $i+1$ at $j\leq i<l$, and fixes the other positions. These cases give an injection on a finite set and hence a permutation. `insertionSlot` takes $l=j+k$ for the zero-based gap $k$ after removing the prefix through $j$.

If the interval at $j$ has length one, `markTail_insertion` identifies the tail starting at $j$ in the new chart, marked at $l$, with the insertion of the singleton labelled by `L j` in gap $k$ of the old tail starting at $j+1$. The proof compares the two adjacent lists entry by entry using the permutation formula. It identifies the marked entry using the length-one hypothesis. No distinctness of labels or lengths is required. This is the combinatorial identification of the term and makes no assertion about operator coefficients.
