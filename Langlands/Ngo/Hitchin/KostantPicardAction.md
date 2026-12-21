# Picard action for a pinned form with a line bundle twist

In `ToralTwist.KostantPair.Centralizer` let $H$ be the regular centralizer
data for a Kostant pair on an outer form over $X$, and let $D$ be a line
bundle on $X$. Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§§4.2.1–3 and 4.3.1–2, printed pp. 57–58, defines the Higgs groupoid
and the action of the groupoid of centralizer torsors on each fibre.

`H.lineGroup D` is the full commutative group scheme over the twisted
Chevalley bundle `H.base.twistedBase D`. It is obtained by applying
`GroupDilation.commGroup` to the scaling of the stabilizer along the
Kostant section. The local frame descriptions transfer affineness
and smoothness from the original centralizer. Pullback along a section
$a$ gives the group $J_a$ used by `Picard` and `testCentralizer`.

Under `GoodCharacteristic` for the pinning, `lineHiggsFiber` uses the
adjoint and characteristic maps twisted by the same $D$. Reductivity of
the outer form supplies affineness of the group acting on the fields.
The stabilizer evaluation `H.lineEvaluation` gives `linePicardAction` on
the groupoids over $a$. On the line-twisted regular locus of the Lie
scheme, `lineEvaluation_regular` identifies the full stabilizer by the
band calculation in `lineGerbe`. The twist itself applies to every pair
in the fibre, even where the field is singular.

For a field point of the parameter scheme, `lineGeometricAction` uses
`geometricPicardAction` on the unframed stack of $J_a$-torsors on the
specialized curve. If $X$ is smooth, `regularGeometricAction` does this
for the restriction `regularParameter` to the generically regular open.
No square root of $D$ is needed for the action.

For the comparison motivated by §§4.5.6–7, pp. 62–63, `lineStackComponents`
assumes a regular semisimple mark, a regular torus chart with finite free
character lattice and surjective covering maps, a `RigidifiedRepresentation`
of the framed family, an algebraically closed test field and a locally finite
type smooth scheme atlas for the unframed stack on the test curve.
`RegularTorusChart.marked_connected` descends geometric connectedness on
the regular semisimple open and pulls it back along the mark. Thus
`RigidifiedRepresentation.stackComponents` applies to the full centralizer.
It sends a component represented by a framed torsor to the component of its
underlying torsor. The comparison does not construct the chart, representing
group or atlas.
