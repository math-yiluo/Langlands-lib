# The Picard action from the split regular centralizer

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.3, p. 42,
uses Lemma 2.1.1 to twist a Springer section by a framed torsor under
its regular centralizer. This construction works here in split pinned
coordinates with the line twist trivialized.

`SpringerComparison` records the adjoint action, characteristic map
and Kostant section conditions together with smoothness and commutativity
of \(J\) and an equivariant extension \(\chi^*J\to I\) of the
comparison on the regular open. `ofComparison` takes
`RegularCentralizerComparisonStatement` as a hypothesis and extracts
these data in good characteristic by selecting the unique extension.

For a disc parameter \(a\), `family` evaluates that extension by
`SpringerDatum.comparison`. Invariance for the adjoint action comes
from the characteristic map. The section identity follows from the
Kostant hypothesis. `picard` uses the group properties of \(J\)
to form the local group functor of \(J_a\). The Lie algebra and toral
quotient are separated after pullback to the disc, so the twisting
construction applies. `action` and `regularAction` specialize the
natural action on an image locus to the whole space and the regular
open, respectively. `regularInclusion_smul` specializes equivariance
of the inclusion to these actions. The result concerns the functors
on residue field algebras.

For Lemma 3.3.1 on p. 42, assume `SmoothSectionOrbit b ε (lieRegular p b)`
and the general frame torsor result `OrbitFrameTorsorStatement`.
`family_hom` specializes `comparison_hom` to the Kostant section.
It identifies the acting homomorphism with the pullback of the canonical
inclusion of the section stabilizer, using the canonical isomorphism
between the two iterated base changes of the ambient group.

`stabilizer` applies `comparison_stabilizer` because the smooth section
orbit contains the section. `referenceRegular` puts the reference point
in the regular open, and `localFrames` lifts a regular section locally
along the smooth orbit map. `regularOrbitIso` then applies the framed
reduction construction to identify the underlying Picard functor with
the regular Springer functor. Its compatibility with multiplication is
`regularOrbitIso_mul`. In these coordinates the unique element carrying
\(x\) to \(y\) is \(yx^{-1}\), so `regularAction_transitive` gives
nonemptiness and simple transitivity on every test algebra.

For the full Springer fibre, `action_coset` computes the action whenever
both classes are represented by loops. The resulting coset is that of
\(\theta(j)g\), with \(\theta\) obtained by evaluating the family at
the reference section. This uses `functorAction_coset` and imposes no
claim that every class over a general test algebra has such a representative.
