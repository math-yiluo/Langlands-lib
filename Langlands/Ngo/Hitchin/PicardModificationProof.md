# Realizing Picard components by modification

`picardModification` proves `PicardModificationStatement` by combining
torsor modification with `picardFamilyComponents` and `etaleFamilyComponents`.
The construction formalizes the interpolation step of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Proposition 5.5.1 and the passage to
a quotient in Corollary 5.5.4 (pp. 98–99), in the generality specified by
`PicardModification`. The transitions and the formula for the class of each
geometric modification are given.

## One torsor for each label

Fix a label $m$. Smoothness of $J$ pulls back to the centralizer $J_a$ on
the whole curve family. In particular $J_a$ is flat and locally of finite
presentation. Using its open immersion into the given affine group,
`FppfTorsor.torsorModificationStatement` glues a $J_a$-torsor $P$ with
frames $s$ on the open piece and $t$ on the étale piece satisfying
\[
 j^*t = g(m) \cdot i^*s.
\]
The torsor in `exists_picard_modification` is chosen before any test or
geometric lift. Affineness over the individual geometric curves enters the
component group construction.

## The transition over a test curve

`FppfTorsor.IsModification.pullback` pulls the frame equation back along
`testCurveMap`. The resulting structure group is the pullback of $J_a$,
whereas the test uses $J$ pulled back along the test parameter. Write $e$
for `FppfTorsor.groupComparison` from the first group to the second.
`FppfTorsor.IsModification.changeGroup` keeps both frames and composes
the transition with $e$. Indeed the transported action uses $e^{-1}$, so
acting by the new transition recovers the old action. This proves
`isTestModification_reindex` with exactly `testTransition`.

Restrict $P$ to an étale test $U$. At a lift of a geometric point $p$ to
$U$, `picardValues` restricts this torsor once more along the lift.
`FppfTorsor.reindexComp` compares these restrictions with restriction
along the composite. The composite is the projection from the curve
at $p$ by `testCurveMap_natural`, which follows by applying the curve
pullback functor to `testProjection_natural`. Isomorphic torsors have
equal classes by `picardClass_iso`. The direct restriction satisfies the
test modification equation, so `GivesGeometricClasses` computes its class
as $q_p(m)$. This proves `picardValues_modification` at every lift.

## Sections of the quotient sheaf

Under the connectedness and rigidification hypotheses,
`picardFamilyComponents` gives stability under restriction and
openness of equality for `picardFamilies`. Each label is locally realized
on $U$ using the identity neighborhood of every lift and the single family
just constructed over $U$. Together with the surjections, kernel identities
and open relations, these are the hypotheses of
`etaleFamilyComponents`. Its conclusion `Realizes` identifies the
stalks compatibly with the projected labels and identifies the sections by
their geometric values with precisely the locally realized assignments.
