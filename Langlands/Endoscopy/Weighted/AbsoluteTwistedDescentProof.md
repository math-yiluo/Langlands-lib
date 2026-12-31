# Absolute transfer on contributing diagrams

`Unramified.absoluteTwistedDescent` proves `AbsoluteTwistedDescentStatement`.
It compares the factors in Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §5.4 (5)–(6), pp. 154–155, for the regular row, surviving
classes and full transfer data in the statement. Each twist comes with an
exponential position and a chart satisfying `RootConditions`, including
odd residue characteristic and a prime-to-residue-characteristic power
annihilating the torsion point. The arithmetic calibration and the Jordan
charts enter separate conclusions.

## Moving to a surviving source

`GeometricTarget.exists_source` moves every contributing diagram to a
surviving source. Otherwise the exclusion of its original label would
prevent the ambient conjugacy class from meeting the twisted coset.
Conversely, `SurvivingClasses.diagram_source` gives a diagram at each
source. The recovered frames `GeometricTarget.frames` turn that witness
into membership of the geometric image in the diagram locus. By
`leviPoint_spec` and injectivity of the realization, its Levi point is the
specified source. This construction works before choosing an integral
position of the target.

At that point `absoluteFactor` equals `sourceFactor` by definition. Both
remove the common scale and the reciprocal component index. The equality
`LeviReading.source_product` gives the pinned product with its two
extensions. With the lifts fixed, `LeviReading.corrected` gives
\[
  \Delta_{\rm abs}=\Delta_{\rm corr}\,C_3,
  \qquad C_3=\texttt{typeThreeCorrection}.
\]
Here the explicit type 3 term uses the division by two of Waldspurger,
*Errata* (3 November 2009), §2, in the corrected product. The compensating
factor is the product of the corresponding character values at two.
For any witnessing diagram, `HyperspecialLifts.absoluteFactor_eq` writes
the absolute factor as the adjoint factor times the source extension
divided by the target extension, using the specified hyperspecial origins.

## The common Lie point

For a refinement of the source indexed by \((y,x)\), let \(t\) be its
transporter and \(\iota(t)\) its ambient image. The restriction of the
ambient character identifies the weighted source factor with the shifted
`groupTerm`. Applying `FullTransfer.groupTerm` gives the comparison with
multiplier \(\kappa_y\). For any preliminary right conjugation \(a\)
from a diagram point \(\delta\) to that source, `GeometricTarget.compare`
gives
\[
  \Delta_{\rm abs}(\gamma,\delta)\,\omega(a\,\iota(t))
  = \kappa_y\,\Delta_y(\bar Y,t^{-1}X_{\rm SC}t).
\]
The inverse translate is the definition of the shifted point in covering
coordinates. `FullTransfer.same_point` identifies its image with the
point of the integral presentation. Thus both evaluations use the
conjugation in (5). The factor formula printed between (5) and (6) on
p. 154 reverses it.

## Calibration and ramification

At the integral position, covering the base Lie point by the row
representatives gives a source index. Its diagram supplies a regular
fibre. `BarredRoots.exists_matching` applies `diagramMatchingClasses`
there and gives the matching needed to form a `HyperspecialRow` with the
supplied lifts. In the normalization of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, I.6.3 (13), p. 164,
`Calibrated.one` evaluates \(\kappa_y=1\) by the integral reference
pairing, directly or after transport. `correction_iff` cancels the
nonzero corrected product and character to show that the corrected
product alone gives the normalized comparison exactly when \(C_3=1\).
`corrected_of_unramified` applies the unit test on the doubled roots.

For the ramified conclusion the Jordan pinnings give rational chambers
and `JordanChart.neutral` supplies the neutral root condition from the
reference endoscopy. Under the stated ramification at every twist,
`zero_of_inertia` gives vanishing of the transferred sum and `detects`
gives nontriviality of each integral character. For each integral element
`permutes` supplies one permutation with the required rational orbit
relation and character law for both the Lie factor and the shifted group
term. Applying `GeometricTarget.weighted_eq` at the two endpoints
independently proves the law for arbitrary diagram representatives and
moves.
