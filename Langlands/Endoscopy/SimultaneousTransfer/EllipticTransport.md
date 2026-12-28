# Elliptic transporters for the graded comparison

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. I, I.4.12, p. 97, (1) and (2), compare elliptic coordinates in a
Levi modulo the twisted Weyl action with the pair coordinates for the
ambient group. This module gives a sufficient criterion for constructing
the row comparison in [CycleTransfer](CycleTransfer.md) for this step.

## Comparing one coordinate

`SourceLevi.Transporter` uses the equality of the two presentations of the
Levi source space, a rational normalizer element, the data of a
[ChartComparison](NormalizerTransition.md), and an automorphism group
presenting the prescribed symmetries of the old coordinate. Each old
representative must admit a square with a representative in the kernel of
the new Weyl projection. The squares give `respects` by intertwining on
tests. Transport along the equality of source spaces and the normalized
factor comparison give `identify` on all matching rows for the very same
change of auxiliary chart. This step uses the row laws and ambient
coherence.

## Choosing transporters

For a proper label \(p\), `LocalFamily.Transitions.EllipticTransport`
uses an action of the twisted Levi Weyl group on the list of elliptic
labels in the Levi family. Each pair label \(i\) over \(p\) has a base
point \(b_i\). Their orbits are disjoint, and every elliptic label \(e\)
admits a rational normalizer with class \(w_e\) taking it to some \(b_i\)
and with transporter data for this comparison. Require lifts of the
stabilizers of the base points to the given lower automorphism groups.

The choice of \(i\) is unique. If \(w e=b_j\), then \(w w_e^{-1}\)
carries \(b_i\) to \(b_j\), so \(i=j\). Applying this to the identity at
a base point gives the section property, and composing a transporter with
the inverse of a Weyl element shows that the chosen label is constant on
orbits. This constructs `EllipticOrbits`. With the proper Levi cover on
the source, completeness of the deeper stable charts and properness of
both kinds of target restrictions, `charts` constructs `LeviChartRows`.

## Use in the filtration

`cyclesOfTransport` uses these charts for each representative proper
Levi, with the row laws from norm density and semisimple descent. It
passes through the coset comparison to construct the graded row data of
`CycleTransfer`. It requires `CyclePatches` for the ambient and each
chosen Levi family, a tower with source and target charts, and its
extension condition at elliptic parameters. The existence of those
analytic inputs and of the transporter data remains a hypothesis.
