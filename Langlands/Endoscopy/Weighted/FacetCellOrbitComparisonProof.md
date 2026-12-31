# Comparing parabolic orbits of cell targets via rational motion in Levi charts

`Langlands.Endoscopy.Weighted.Facet.cellOrbitComparison` proves
`CellOrbitComparisonStatement` from `FacetCellCovering`. For two cell targets
realized over both fields, a rational point of the parabolic carries the first
target to the second over one field if and only if a rational point of the
corresponding parabolic does so over the other. The proof transfers the
motion of a Levi point between the two Levi charts.

## Setting

`Y : Inherited t S W v₀ e P` and `Y' : Inherited t S W v₀ e P'` are inherited
data over two local fields `F` and `F'` with the same transport `t`, words `W`,
base position `v₀` and Euclidean identification `e`. `J : Y.Parabolic T q` and
`J' : Y'.Parabolic T q` are parabolics with the same root data. Their Levi charts
`J.L` and `J'.L` are charts on the root subsystem `T`, embedded in the ambient
charts by `J.l` and `J'.l` with `Y.C.Restricts J.L J.sub J.l` (and the same for
`J'`). The positions `w₁ w₂` satisfy `t.Position`.

We use the prime condition `WaldspurgerGood N (ringChar k)` and the rank
bound `finrank ℤ D.X ≤ N` throughout the transfer.

## Transfer of a Levi point

`Inherited.Parabolic.carries_transfer` starts with a rational point `l` of
the Levi of `J` such that `Y.C.Carries w₁ w₂ (J.l l)`. Here `J.l l` denotes
the image of `l` on rational points.

1. `FacetExtensionStatement` for the ambient chart `Y.C` (normalized by `W`
   through `Y.words`, realizing `t` through `Y.realizes`) and the restricted
   chart `J.L` (through `J.restricts`) turns this into
   `J.L.Carries w₁ w₂ l`.
2. `subsystemTransportStatement` (module `FacetSubsystemTransportProof`)
   gives a transport `s` on `T` with `t.Restricts s J.sub` and
   `J.L.Realizes s`, and likewise `s'` for `J'.L`. By
   `Transport.Restricts.unique` (module `FacetSubsystem`), `s = s'`. So both
   Levi charts realize the same transport, and by
   `Transport.Restricts.position` the points `w₁ w₂` are positions of `s`.
3. `coordinatesStatement` (module `FacetCoordinatesProof`) gives coordinates
   on `J.L` and on `J'.L`, and `Chart.NormalizedBy.restrict` shows that both
   Levi charts are normalized by the words `W`.
4. `FacetMotionStatement` for the two Levi charts then gives a rational point
   `h` of the Levi of `J'` with a graded motion from `w₁` to `w₂`. Its
   component `GradedMotion.carries` is `J'.L.Carries w₁ w₂ h`.
5. `FacetExtensionStatement` for `Y'.C` and `J'.L` turns this back into
   `Y'.C.Carries w₁ w₂ (J'.l h)`.

`leviOrbitComparison_of_motion` proves `LeviOrbitComparisonStatement` by
applying this transfer in both directions, exchanging the fields for the
converse. Only `t.Position w₁` and `t.Position w₂` are needed from the
position hypotheses.

## From Levi points to parabolic orbits

`cellOrbitComparison_of_motion` applies `cellOrbitComparison_of_leviOrbitComparison`
from `FacetLeviOrbit`. Each cell target supplies its own position proof.
Given a carrying product of a Levi point and a unipotent point,
`Inherited.Parabolic.carries_levi` shows that the Levi factor alone carries
the first target to the second. After transferring that motion, take the
identity for the unipotent factor over the other field. This argument uses
only the positions of the targets, so it applies in particular to the
realizations in the statement.

Finally, `cellOrbitComparison` obtains `FacetMotionStatement` in each order
of the fields by applying `facetMotion_of_pairedMoveAll` from `FacetMotionPaired`
to `facetPairedMoveAll` from `FacetPairedMoveAllProof`. It uses
`facetExtensionStatement` from `FacetExtensionProof` for each field.

## Mathematical content

The comparison is the field independence of motion inside the Levi of a
parabolic, as in Waldspurger's proof of Lemma 3.11. Here it is obtained by
viewing the Levi as a chart on a full-rank root subsystem in its own right. The
field independence of rational motion between positions is
`FacetMotionStatement`, applied to the Levi charts. The identification of motion
in the Levi chart with motion of its image in the ambient chart is
`FacetExtensionStatement`, applied in each field.

## Sources

- J.-L. Waldspurger, *Endoscopie et changement de caractéristique : intégrales
  orbitales pondérées*, Ann. Inst. Fourier 59 (2009), no. 5, proof of
  Lemma 3.11 (p. 1775).
