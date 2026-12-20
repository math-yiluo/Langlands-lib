# Picard equivariance of the change of frame

The compatibility of the actions in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Proposition 3.5.1, pp. 43–45, involves an isomorphism
of groups as well as one of spaces. `Picard.ActionIso` packages both
natural isomorphisms and their equivariance on all affine tests.

Take two Springer data with centralizer families over separated targets,
with smooth affine commutative centralizer groups and flat affine ambient
group locally of finite presentation. The Springer targets are separated
as well. Suppose the two centralizer maps at the reference sections are
conjugate by an integral section, via an isomorphism $e:J\to H$. Assume
that extending the action on a framed torsor suffices for membership in
each fibre (`DetectedBy`). The centralizer families give the converse.

`Conjugates.actionIso` equips `Conjugates.fibreIso` with equivariance.
The group isomorphism `Picard.extensionIso` extends structure group along
$e$ and back along $e^{-1}$. The composition and identity laws for
extension give the two inverse laws.

For a Picard class represented by a loop $j$, `smul_loop` identifies the
effect on the underlying Grassmannian point with translation by the
image of $j$ under the centralizer map. This uses the twist formula for
an arbitrary framed torsor. The two orders of applying the action and
the change of frame therefore agree by the conjugation identity.

For an arbitrary Picard class, `localRepresentative` supplies a loop
representative after a faithfully flat extension of the coefficient
algebra. Naturality reduces the equality over that extension to the
loop calculation. `grassmannianInjective` reflects this equality along
the injective coefficient map. The argument requires no global loop
representative for either class.
