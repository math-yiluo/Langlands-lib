# Common Levi representatives at the integral twists

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 153–154, chooses the same representatives in (3) after adjusting the
transporters. `DiagramCommonClassesStatement` states the specialization of
the [class comparison](DiagramForwardRestrictedClasses.md) and the
[common representatives](DiagramForwardRepresentatives.md) to the
[parameter of a compact argument](DiagramMatchingParameter.md).

The base field is a nonarchimedean local field of characteristic zero.
The hypotheses include `WaldspurgerGroupBound` for the original group
of the diagram, quasi-splitness of the group indexed by `b`, rational
chambers for `p` and `n`, and the based condition
on that shift. The unramified diagram, aligned charts, differential and
matching parameter \(J\) are given. The smaller Levi, its cover and the
two shifted sets \(V,W\) are conclusions. `IdentifiesClasses` compares
the classes for \(J.q\) as in (4). `CommonRepresentatives` supplies the
projection and representatives for both sets, including the finite
simply connected refinement with \(a^{-1}X_{\rm SC}a\) as in the
integral of (5). The assertion concerns the indexing in (5)–(6).
It includes no transfer factor identity.

Write \(N\) for the geometric neutral centralizer of the torsion point
\(\eta\). For a twist \(y\) with \(y\eta y^{-1}\) integral,
`DiagramIntegralTwist` records a correction \(d\in N\), a rational
automorphism induced by \(yd\), and an isomorphism of the neutral
centralizers extending to their intersected models. This keeps the
target \(y\eta y^{-1}\) fixed. `diagramIntegralTwist_exists` applies
`transportedTwist` to realize the action and its connected fixed group,
then `unramifiedTwistComparison` to obtain these data. The lemma
`DiagramIntegralTwist.transport` applies `diagramShiftTransport` with
the identity on the pinned source and changes the embedding by the
corrected automorphism. It removes the identity from the torus inclusion
and retains the image \(yNy^{-1}\).

The main statement allows **any** such correction at each integral
twist. Both torus transports use the same \(y\). The differential of
the corrected embedding, followed by scalar extension, maps \(W\)
bijectively to the rational part of \(y\cdot(N\cdot J.Z₀)\). Fixing
one \(x\in V\) gives a single finite set of indices, independent of
\(y\). At each twist the images of its representatives under inclusion
and this differential meet every orbit of the rational points of
\(yNy^{-1}\) exactly once. The integrality condition is on the chosen
representative of the twist. The statement imposes no such parametrization
on twists having no integral representative. This module proves the two
lemmas about the correction and states the common class assertion.
