# The three row characters

`MiddleTrace.comparison` specializes the linear algebra of `MiddleEuler` to
the traces in `MixedOperators.HasParameter`. Let $R$, $P$ and $Q$ denote the
standalone parameters for the swapped base, complementary and distinguished
rows, respectively. The pair parameters are $A=R^\vee\otimes P$ and
$B=Q^\vee\otimes P$.

The Artin restriction of a swapped parameter evaluates the original parameter
at $((w,D(w)),b)$, with $D$ the Artin norm diagonal and $b$ the new Deligne
variable. For a tempered original parameter the last argument acts trivially.
This applies to the base and to each complementary summand. The distinguished
trace is the base trace multiplied by $\operatorname{tr}(b)$ by
`MixedOperators.Shape.trace`. Passing to the dual replaces $b$ by $b^{-1}$,
which has the same trace in $\mathrm{SL}_2$. The rank hypothesis gives
$\dim B=2\dim A$, so `MiddleEuler.shift` applies.

For reversal, transport the action of the quadratic lift through
`standaloneWeilEquiv`, using the identity for the untwisted case. Preservation
of the common-closure norm gives preservation of base degree. Cancelling the
positive residue degree in `standaloneWeilEquiv_degree` gives preservation of
standalone degree. The norm diagonal is also preserved.

The invariant pairing in `HasParity` identifies the character with its value
on the inverse conjugated argument. `shapeParity` provides this pairing on
the swapped base, and swapping the two special linear variables transports
the complementary pairings. Restricting at $b=1$, summing the complementary
traces and multiplying by the dual base trace gives the hypothesis of
`MiddleEuler.reciprocal`. Only the invariant pairings enter this trace identity.
