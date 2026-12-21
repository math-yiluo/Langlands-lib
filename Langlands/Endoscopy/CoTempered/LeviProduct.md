# Determining a Levi product identity from one GL transfer

`LeviProductStatement` is a conditional reduction of the twisted
character comparison in AGIKMS, *Local intertwining relations and
co-tempered A-packets*, §1.10, pp. 30–31, and the product argument in
Lemma 6.3.1, pp. 106–107. It applies to an arbitrary signed permutation,
including one on an empty set of blocks. The matching hypotheses for
these permutations are explicit. Lemma 6.3.1 treats the maximal case.

Fix the operator system `R`, a presentation `p`, its second countability
data `F`, block twists `U`, a Weyl element $w$, a full residual component
representative $s$, and an element $\epsilon$ satisfying
`Tempered.ResidualComponent`. Assume `SignedLifts`, ECR2 on the residual
packet, and equality of the pairings of occurrences with the same label.

Write $H$ for a target group for the GL transfer. In `LeviProduct.Matching`,
`stable` is a supplied linear functional on its tests, and `joint` is a
supplied full matching relation between Levi tests and functions on $H$
times the two residual endoscopic groups. In particular, it sees a sum of
tensors as a function. For each matched pair with target
$g\otimes\sum_j k_j^+\otimes k_j^-$, assume that the full paired trace
is `stable g` times the sum of the residual endoscopic values of $k_j$.
`pairedTrace` uses the product Haar measure, sums over occurrences with
the residual Arthur weights, divides by the residual component index,
and uses the original extension left multiplied by the inducing action
of $(1,\epsilon)$.

The remaining hypotheses on this relation concern **one** GL test $f$
and target $g$ with equal nonzero signed GL trace and stable value.
For every supported residual test $h$, assume a residual matching sum
that also matches jointly after adjoining $f,g$. Require the residual
`TensorRelation` at each such length other than one. On the complementary
component in the full even orthogonal case require a joint match with
zero. In both clauses the source is $f$ tensored with the left translate
of $h$ by $\epsilon^{-1}$ in the convention of `Hecke.TestFunction`.

The conclusion is `F.ProductIdentity U w s` for the given operator
system. This includes determinant compatibility of the shifted extensions
and the trace formula for **every** GL test. No multiplication law for
these extensions is assumed. The result does not establish existence of
the matching transfers or the full normalization identity.
