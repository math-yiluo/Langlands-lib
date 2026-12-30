# The geometric identity on the two Haar lines

`twistedHaarEpsilon` proves
[TwistedHaarEpsilonStatement](TwistedHaarEpsilon.md). We keep the measured
comparison, both local induction hypotheses and the germ expansions fixed.
Write \(T\) for the restricted space of compact classes and \(dg_0,dm_0\)
for the source measures on the group and its Levi.

## Cuspidality

For each proper Levi \(R\) of \(M\), `DescentCoverage` supplies a row
with normalized constant term \(c\). By
[component vanishing](TwistedCuspidalProof.md), \(c\) kills every compact
component of \(\epsilon(f)\) for \(f\in T\). In `ambient_eval_zero`, lift
one such component to a compact test function. `NormalizedTerm` gives a
representative of its image under \(c\), so `SourceRestriction.evaluation`
identifies the value at a common regular point of \(R\) with the ambient
orbital value of the component. Take the component at the height of the
ambient point. Its height indicator is one, giving vanishing on the
whole almost compact class. This puts \(\epsilon(f)\) in `cuspAlmost M`.

## Pairing and uniqueness

Let \(a\) and \(b\) be the test coordinates for \(dg_0\) on \(T\) and
\(dm_0\) on `cuspAlmost M`. Restrict the codomain of \(\epsilon\) as
above and set \(e=b^{-1}\circ\epsilon\circ a\). The map is independent
of the choice of evaluation extension \(Z\) and the Haar coordinate used
in the pairing. Existence of such an extension follows from
`Epsilon.evaluation`.

`include_coord` commutes the inclusion of \(T\) with test coordinates
by tensor induction. In `haarIdentity_iff`,
[cancellation of the dual Haar factors](../../Analysis/Local/HaarLineProof.md)
allows us to pair in the fixed coordinate \(dm_0\). Surjectivity of the
distribution coordinate reduces the asserted identity to
\[
 Z(\delta)(b(e(f))) = I^{\mathcal E}(\delta,a(f))-I(\delta,a(f))
 \qquad (\delta\in\texttt{sourceGeom M}).
\]
Here the coordinates on the two subspaces are viewed in their ambient
quotients. `twistedSupport` places each such distribution in the support
space for which [the measured comparison](TwistedMeasuredDefectProof.md)
gives this identity.

Fix any one admissible \(Z\) and any one pairing coordinate. For a second
map satisfying the identity in these choices, specialize to the common
regular evaluations. `sourceStabilityLaws` places them in `sourceGeom M`,
and `Epsilon.evaluation` identifies their extensions with evaluation on
almost compact classes. The uniqueness clause of `Epsilon.Realizes` then
identifies the outputs in the fixed Levi coordinate. Injectivity of \(b\)
gives equality of the maps.

Finally, let \(dg=s\,dg_0\) and \(dm=r\,dm_0\). Applying
`HaarLine.testCoord_change` on each group gives
\[
 [e(f)]_{dm}=r^{-1}\epsilon(a(f))
   =r^{-1}s\,\epsilon([f]_{dg}),
\]
since \([f]_{dg}=s^{-1}a(f)\) and \(s\ne 0\).
