# The mixed step with a directly indexed inner packet

This version of case (4c) of Lemma 7.2.3 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
arXiv:2410.13504v3, uses the replacement and comparison of §7.6.
It is intended for the inner split plane, where a single GL factor of
degree one beside the split group of rank zero falls outside the boundary
condition on presentations.

`MixedPlaneLift` records the smaller presentation, its Aubert comparison,
the marked occurrence with its paired operator, column and analytic paths,
the fixed Weil labels and gamma expansion. It requires the replacement
residual degree, agreement of the GL factor, preservation of good type,
and the same residual member and generator. `MixedPlane` supplies the
models, including the jointly surjective equivariant family indexed by the
inner packet over a subsingleton base. In good type `MixedPlane.Same` is
also required. Construction of these data for particular local groups is
an additional problem.

`MixedPlaneLift.mixed` assumes case (c) and the packet hypothesis at the
original group. The block count in case (c) permits removal of the two
copies in `mixedReplacement`. Its degree formula and positivity at the
bottom of the chain give strict decrease of the residual degree. The
one-block balances add the same contribution on both sides, giving strict
decrease of the ambient degree as well. The original packet hypothesis
therefore gives both the lower packet hypothesis and, with local character
independence, `StarMixedFacts`. The marked realization identifies the
operator on the column. `starDiagram` gives specialization and commutation
at the lower group. `MixedPlane.action` supplies the action on the splitting,
and `MixedPlane.equation` transports the scalar equation. Together these
prove `StarPacketMixed` for the original case.

`StarPacketMixed.equation` applies to any such witness. The one-block
and summand calculations give the action on the marked member via
`starMixedAction`. The commuting scalar specializes by `starScalar`, and
the last implication in the witness gives the original equation.
