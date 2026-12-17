# The square action in outer frames

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.2.3, pp. 31–32,
uses the map $t\mapsto(2\rho(t),t^2)$ before Lemma 2.2.5. Here $2\rho$
denotes the sum of the positive coroots. We construct the cocharacter
and Lie scalar action over an arbitrary base scheme of a twisted form.
The equivariance assertions concern morphisms of schemes on all tests.

`TwistedGroup.exists_fixedHom` descends a group homomorphism fixed by
every change of frame. Its source has trivial action. `twistMap` descends
the underlying morphism, and checking multiplication in each outer frame
makes the result a group homomorphism. `principalGm_pinned` applies
`map_principalCocharacter` to the lift of a based automorphism. Thus
`TwistedGroup.pinnedPrincipal` constructs `TwistedGroup.Principal` without
any extra invariance hypothesis. For other actions `TwistedGroup.principal`
requires fixedness explicitly. The formula in `Principal.frame` follows
by comparing the units before and after base change via `splitScalar`.

`TwistedGroup.exists_lieDilation` pulls the split action back along the
base morphism, identifies the two multiplicative groups, and changes
coordinates by `splitLieChart`. On affine tests the differential of a
group automorphism is linear. This proves the compatibility needed for
`TwistedSpace.descendAction`, using the unchanged multiplicative group
and the Lie twist. The descended action commutes with the adjoint action
by `splitLieFrame_adjoint` and the split commutation formula.

For a `ToralTwist.KostantPair` in good characteristic, take a dilation on
the toral twist, the Lie dilation above and a principal cocharacter in
the sense of `Principal`. The root datum equivalence used in the pair
intertwines the quotient actions by `ToralDilation.baseIso_inv`. After
pulling back to any test with an outer frame, the two maps of the pair
become the split characteristic map and section. This reduces
`KostantPair.dilation` to `characteristicDilation` and `KostantPair.square`
to `IsKostantSection.square`. Equality on these tests implies equality
everywhere by `EtaleRightTorsor.hom_ext`. In particular the section satisfies
$$
\epsilon(t^2 a)=\operatorname{Ad}(2\rho(t))\big(t^2\epsilon(a)\big).
$$
The line bundle and torsor in Lemma 2.2.5 are separate from this calculation.
