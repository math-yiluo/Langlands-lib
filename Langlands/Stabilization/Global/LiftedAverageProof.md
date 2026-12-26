# Proof of the lifted averaging formula

`liftedAverage` proves `LiftedAverageStatement`. For one summand let
$D=\pi_S(f)$ and let $I$ denote the equivalence in `Transport`.
The operator attached to the pullback with coefficient $c$, after
insertion of the lift of $T$, is
\[
 ca\,I R_S(r)D I^{-1}.
\]
To see this, evaluate at $I\eta$ and use the pointwise intertwining
formula. Integrability follows by composing the original integrable
vector function with the bounded map $I R_S(r)$ and the
measure-preserving isomorphism. Change variables and move the bounded
map through the integral. The postcomposition lemma gives trace-class
membership of $R_S(r)D$. Rectangular cyclicity cancels $I^{-1}I$ in
the trace, and scalar linearity gives $c(a\operatorname{tr}(R_S(r)D))$.

On each vector, integrate the finite sum using the integrability just
proved. The pointwise identity of tests identifies the resulting
operator with the lifted operator of $g$. Induction on a finite set
using trace-class closure and trace linearity gives the sum of the
traces. The individual pullbacks need no separate membership in $Q$.

Finally, for `Realizes` the membership of the outer average
`A.average f` in $Q$ is the field `symmetric` of `StandardTraces.Blocks`.
For its value, apply the first part to the transports in the field
`transport`, taking the same ordinary test for all outer automorphisms,
with coefficient the reciprocal of their number and transport scalar one.
In each summand apply the first identity of `StandardFourierStatement`,
reindex by the label equivalence and use the dual character and
composition-factor equalities. The result is precisely the normalized
sum of `StandardTraces.raw` required by `Realizes`.
