# Module induction on the actual Bernstein block

For a cuspidal datum of the standard family, let \(D\) be the inertia
block of its representation of the rational Levi and \(\Omega\) the
associated saturated Bernstein block of the ambient group.
`bernsteinInertiaBlockInductionFunctor` is the restriction of actual
normalized parabolic induction to these two full subcategories. Its
object map uses the induced-inertia membership result and the proved
cuspidal-support existence theorem. Support comparison and
induced-inertia Jacquet exclusion remain explicit hypotheses.

`bernsteinInertiaProjectedOppositeJacquetFunctor` applies the actual
opposite normalized Jacquet functor and projects to \(D\), using
`rationalCuspidalInertiaDecomposition` on the rational Levi.
`bernsteinInertiaBlockInductionAdjunction` composes the factor-inclusion
adjunction with second adjointness, then restricts to the full ambient
block. No equivalence of module categories is needed for this step.

`bernsteinInertiaInductionEndModuleIso` applies the categorical
scalar-extension comparison to this adjunction. It uses an object of
the Levi block and its actual induced object whose Hom functors are
equivalences with their endomorphism-module categories. The
endomorphism ring map is the actual induction map. Scalar extension
uses the balanced quotient on left modules over the opposite rings,
i.e. the tensor product of right modules in the source's order.

`bernsteinSummandInductionEndModuleIso` takes the source's
\(\Pi_D=\mathrm{c\text{-}Ind}_{M(F)^0}^{M(F)}\rho_0\), for an irreducible
\(\rho_0\) embedded in the restriction of the cuspidal datum to the
common norm kernel. The Levi Hom equivalence of VI.4.1,
`rationalSummandHomEquivalence`, uses a lifted base representation. That base is isomorphic to the
original one at the chosen carrier universe, and the two inertia
block properties therefore agree. The ambient Hom equivalence uses
the VI.10.2 reduction to induced progenerator independence and
second adjointness, with the represented VI.5.2 theorem supplied.
The computed comparison between literal and represented induction
identifies the two induced objects; `coyonedaChangeIso` transports
their Hom functors along conjugation of endomorphism rings. Thus the
specialization needs no supplied Hom equivalences. It retains the
support comparison, the induced-inertia Jacquet exclusion, the
independence of the induced progenerator and second adjointness.

Source: David Renard, *Représentations des groupes réductifs p-adiques*,
French edition dated 9 July 2026, VI.10.4, (VI.10.4.1)–(VI.10.4.3),
printed pp. 209–210 / PDF pp. 215–216.
Registered as `renard-2026-representations-groupes-reductifs-padiques`,
SHA-256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
