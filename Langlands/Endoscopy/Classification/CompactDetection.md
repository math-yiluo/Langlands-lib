# Detecting trivial finite actions with compact open tests

Suppose a finite group $H$ acts linearly on each member of a finite family of admissible smooth complex representations of a totally disconnected locally compact Hausdorff group $G$. Each action commutes with the corresponding $G$-action. Fix a Haar measure and any open subgroup $U$ of $G$.

`CompactDetection.trivial_of_indicators` assumes that, for every compact open subgroup $K$ contained in $U$, the sum of the twisted distributions evaluated on the normalized indicator of $K$ has the same value at each $h$ in $H$ as at the identity. It proves that every $h$ acts as the identity on every member of the family. The sum counts repetitions. The representations can be reducible.

`fixedAction` restricts the commuting action to the vectors fixed by a subgroup. For compact open $K$, `trace_indicator` identifies the twisted distribution with the character of this restricted action. Indeed, the integrated normalized indicator maps into the fixed space and acts there as the identity. The finite-rank trace can therefore be computed on this finite-dimensional space by `FiniteRankEnd.trace_eq_subspace`.

`trivial_of_sum_trace` averages the resulting finite character equality over $H$. By Mathlib's `Representation.card_inv_mul_sum_char_eq_finrank` the sum of the dimensions of the $H$-invariants equals the sum of the ambient dimensions. Each invariant dimension is bounded above by its own ambient dimension, so every invariant space is the whole space. Finally each smooth vector is fixed by a suitable compact open subgroup inside $U$.

This is an internal lemma for the passage from sums of normalized intertwining traces to operators in the setting of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §1.10, pp. 30–32. Its proof uses only finite group averaging, admissibility and the Hecke projection formulas. Construction of the actions and verification of the trace equality are separate inputs.
