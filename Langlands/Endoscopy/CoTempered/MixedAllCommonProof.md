# Ordered transfer at every label of the mixed pair

`MixedAllCommon.allCommon` proves [AllCommonStatement](MixedAllCommon.md).
Write $y=P.y$ for the source and $x=P.x$ for the target. At a label $s$
of $y$, `Geometry` supplies cuts $Z$ at $(y,s)$ and $Y$ at
$(x,T.\mathrm{move}(s))$. The proof constructs
[MixedAllFactors.Conditions](MixedAllFactors.md) for the given duality
$J$ and label map $T.\mathrm{move}$. Tests travel from $x$ back to $y$.

## Signed transfer at the source

`endoscopic_of_ordered` works at a single key and label, without a
co-temperedness assumption. Apply it to $Z$ and fix a triple of virtual
characters $v,v_+,v_-$ satisfying `SpectralPair`. Let $f$ be a supported
test matching a pair whose connected tests at the chosen keys are
$t_+,t_-$. Both satisfy the support condition at zero because zero belongs
to the plus subgroup. Using `ModelsAt.agreement`, `Lemmas.expansion` and
`Lemmas.character`, expand the three values of `J.realize` by the three
model induction identities in [Inputs](../Classification/OrderedAubert.md).

For each pair of cuts $(q,r)$ put
\[
 b(q,r)=(J_q^+(v_+)\otimes J_r^-(v_-))
          ((t_+)_q\otimes(t_-)_r),
\]
where $J_q^+,J_r^-$ denote the two Jacquet distributions and subscripts on
tests denote normalized constant terms. For an ambient cut $p$,
`Lemmas.jacquet` uses realization, smooth transfer and lifts to express the
Jacquet distribution on supported tests as a sum over Weyl labels $z$.
Support preservation allows evaluation at $f_p$. By `Lemmas.induction`,
using realization, support preservation and descent, the $z$ term is
$b(j(p,z))$ for the ordered pair $j(p,z)$ selected by that label.

`Lemmas.sign` converts the supplied coefficient counts into the
[weighted sign identity](../Classification/LeviSubdivision.md). With the
ranks of the three families denoted by $a_p,a_q^+,a_r^-$, `signed_expansion`
therefore gives
\[
 \sum_p(-1)^{a_p}\sum_z b(j(p,z))
 = \sum_{q,r}(-1)^{a_q^+ + a_r^-}b(q,r).
\]
Evaluation on the pure tensor factors $b(q,r)$ into two values. Splitting
the sign and applying `Fintype.sum_mul_sum` identifies the right hand side
with the product of the two factor expansions. This is `EndoscopicAubert`
at $s$.

## Decomposition at the target and transport to the source

For each supported target test $f$, choose an orbital match in the span
of connected products. [Ordered lifting](../Classification/OrderedLifting.md)
turns `Y.PureImage` into `Y.SplitMatches`. It gives $f=\sum_j g_j$ with
each $g_j$ supported and matching a pure tensor in orbital integrals.
`Y.Realizes` gives packet matching for each pair. Applying the linear
character of any irreducible to this same sum gives `decompose`.

For `transport`, start with any supported matching pair at the target.
`T.det` identifies membership in the two plus subgroups, so transporting
$f$ along `T.hG` preserves support. On each ordered side,
[alignment](MixedAllAlign.md) identifies the group indices of the chosen
keys. By `PacketTable.group_eq` and injectivity of `PacketTable.index`,
the groups themselves agree. The two parameter presentations then identify
the factor groups. `lift_test` casts the connected test along this equality
and uses `atKey_heq` and `connected_val_heq` to retain heterogeneous
equality also for the underlying tests at the keys.

Use `Y.Realizes` to pass to the orbital equations.
[OrderedOrbits.Covers.matches](../Classification/SwapOrdered.md) uses one
covering row for all three tests in each equation at $Z$. The transported
tensor thus matches the transported ambient test. The realization in
`Z.Inputs` gives packet matching at $y$, with the required heterogeneous
equalities for both connected tests.

## Character and component conditions

By [model duality](../Classification/LocalAubertModels.md) the sign is
$(-1)^{\mathrm{rank}(\pi)}$, whose square is one on every group.
`virtual_test` rewrites the character by `theta_dual`. On the even
orthogonal group the support condition selects the outer computation
outside the plus subgroup and the inner computation inside it. For every
other kind the distinguished subgroup is the whole group, so the inner
computation applies. At the two source factor keys use the same argument
at zero on connected tests.

`ModelsAt` supplies surjectivity and the compatible determinant actions.
`splitComponentTests` gives the component decomposition at $x$ in the even
orthogonal case. The source ECR2 identity comes from `Aligned.facts.source`.
The principal comparisons on the individual factors remain separate from
these common conditions.
