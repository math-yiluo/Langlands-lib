# Solving the invariant recursion

`heightRecursionLaws` proves `HeightRecursionLaws`, the conditional
recursion theorem of the module `HeightRecursionStatement`, derived from
Mœglin–Waldspurger II.1.6–7.

Fix an index $i$ and assume the recursion and localization for every
strictly smaller index. Apply the raw difference $J_i-\sum_l I_l\phi_{li}$
to a conjugation difference. The two conjugation identities and interchange
of the finite sums give a sum of expressions

$$J_k(\gamma,q_k)-I_k(\gamma,[q_k])-\sum_l I_l(\gamma,\phi_{lk}(q_k)).$$

These vanish by the smaller recursions or because $q_k=0$. The density
inclusion now makes the entire orbital kernel vanish under the difference
(the private lemma `descent`).

Evaluating a height component on a regular orbital coordinate multiplies
that coordinate by the indicator of the given height (`WeightedCharacters.slice_eval`).
Thus on the component at $z$ the multiplier on the input of $\phi_{li}$
acts by its value at $p_{li}(z)$ (`component_multiplier`). The smaller
distributions on a generator depend only on the component at its
prescribed height, and these heights project to $h_i$. Consequently the
raw difference satisfies the multiplier identity (`diff_height`). Using
the indicator at $h_i$ gives finite height dependence on each generator.
Induction on the linear span preserves this property by taking unions of
finite sets in the addition step (`span_finite`). `equivariantLaws` then
extends the row to the almost compact quotient, with the single component
formula on generators (`one_step`).

To solve the simultaneous equations, remove a maximal element from a finite
downward closed set. Solve on the remainder by induction and insert the new
row by the preceding argument. Every row uses only its strict predecessors
(`diff_congr`), so the previously solved rows remain valid (`build_rows`).
Finally, well-founded induction compares two solutions (`unique_rows`). The
compact formulas agree by equality at smaller indices, and
`FiniteComponents.ext` makes the almost compact rows equal.
