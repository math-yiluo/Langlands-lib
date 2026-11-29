# Transport of an adjunction by progenerator Hom functors

Let \(L:\mathcal C\to\mathcal D\) be an additive functor with right
adjoint \(R\), where the preadditive categories have a common morphism
universe. Fix \(P\) in \(\mathcal C\) and use \(L(P)\) in \(\mathcal D\).
`inducedEndRingHom` is the map of endomorphism rings given by \(L\)
on morphisms. It is injective when \(L\) is faithful.

`restrictEndModuleIso` compares the right \(\operatorname{End}(P)\)-module
functors on \(\mathcal D\) given by
\(\operatorname{Hom}(L(P),-)\) with scalars restricted along that ring
map and \(\operatorname{Hom}(P,R(-))\). The adjunction's additive
Hom equivalence is linear because naturality in \(P\) intertwines the
two precomposition actions. Naturality in the target makes this a
natural isomorphism. Right modules are written as left modules over
the opposite rings.

If both Hom functors are equivalences with their module categories,
`induceEndModuleIso` identifies the transported left adjoint with the
balanced-quotient scalar extension of `UnitalScalarExtension.functor`.
Indeed, the transported right adjoint is restriction of scalars by
`restrictEndModuleIso` and the counit of the target equivalence.
Uniqueness of left adjoints gives the comparison, without requiring
commutative endomorphism rings.

This is the categorical argument in Renard (VI.10.4.1)–(VI.10.4.2).
It applies when the Hom equivalences and the adjunction on the
representation blocks are available; it does not prove them.
Source: David Renard, *Représentations des groupes réductifs p-adiques*,
French edition dated 9 July 2026, printed pp. 209–210 / PDF pp. 215–216.
Registered as `renard-2026-representations-groupes-reductifs-padiques`,
SHA-256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
