# Standard integrals on a restricted representation

`RestrictedIntegralStatement` gives the convergence step in the comparison
of intertwining operators in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, III.2.6, pp. 336–337. The radicals
lie in the smaller group under the indicated identifications. A complex
twist of the model therefore enters the restricted integral through its
restriction to the ordinary Levi subgroup.

Use the `SectionInclusion` hypotheses at two parabolics $L,Q$ of the
model and their counterparts $L_0,Q_0$ on the source. Assume the Levi
extension $V$ satisfies `Untwists`. Identify the source left quotient
$(U_{L_0}\cap U_{Q_0})\backslash U_{Q_0}$ with its model counterpart
by a measurable equivalence induced by the group inclusion. Assume the
equivalence carries the specified source quotient measure to the
specified model quotient measure.

Choose Levi height coordinates on both sides and tempered pairs $τ,σ$
with an equivalence $U$ identifying the ordinary restriction of $τ$
with $σ$. In both parabolics the section maps on the source are obtained
by restricting the corresponding section maps in the model and applying
$U$. Take complex parameters $z,z_0$ whose values agree on the ordinary
image of the source Levi.

If a continuous linear map $A$ between the two coordinate spaces
satisfies `StandardIntegral` for the model at $z$, the same map
satisfies `StandardIntegral` on the source at $z_0$. Absolute
integrability here is scalar integrability after pairing with each
smooth dual vector. Such a vector pulls back along $U$ to a smooth
functional on the model by the open central product and finite length.
One can then change variables in the scalar integrals without a volume
factor. This implication concerns the defining integrals at the stated
parameters and makes no assertion about poles of their continuations.
