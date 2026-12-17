# The sheaf of compatible torsor points

For a patch $B=(P,Q,e)$ and a scheme $T$ over $S$, a `Family B T` assigns
points of $P$ to each pair $W\to T$, $W\to U$ and points of $Q$ to each pair
$W\to T$, $W\to D$. Each assignment is a `Values` structure. Its points lie
over the specified base maps and are natural in $W$. Whenever both lifts are
available, the two values must satisfy `Rel B`, the matching relation defined
in `TorsorExcisionOverlap`. Precomposing the maps to $T$ defines the presheaf
`families B`.

## Evaluation on the two pieces

Given $a:T\to U$, evaluation at $(1_T,a)$ determines a family by uniqueness
of maps to $U$ and uniqueness of `rightPt`. Conversely `fromP` uses pullback
of the given point and `rightPt` to construct the family. Over $b:T\to D$,
`fromQ` uses `leftPt` for the open part and `extendPt` for all lifts to $D$.
To check `Family.ext_q`, equality at $b$ gives equality of all values over $U$.
For any other lift to $D$, compare it to the restriction of $b$ using the
cover `split_mem`. On each part the desired equality follows from one of the
equalities already proved. The lemmas `eval_fromP` and `eval_fromQ` check
that the assigned point is recovered.

## Descent and the action

`glue_values` constructs each value separately. Pull the covering sieve back
to $W$ and glue the local points in the represented sheaf of the total space.
Uniqueness gives naturality, and the equation for the projection is local.
In `families_sheaf` the two assignments glued in this way satisfy `Rel B`
because equality with `rightPt` can be checked on the same pullback sieve.

`Family.translate` acts on every value by the restriction of a group point.
Given two families, the unique translating elements for corresponding values
form natural families by simple transitivity in the fibres. On the overlap,
translating both values preserves `Rel B`. Uniqueness of the related point
and of the translating element then identifies the two translations.
`gluePair` glues them to the unique element of $G(T)$ carrying one family to
the other. This supplies simple transitivity in `action`.
