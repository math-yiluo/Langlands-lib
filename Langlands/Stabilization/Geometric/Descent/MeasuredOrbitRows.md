# Realizing the projected mass at a measured rational lift

This is an internal step in the invariant calculation of Arthur, *A stable
trace formula II. Global descent formulas*, §1, (1.4), pp. 11–16. The inputs
are motivated by *A stable trace formula I. General expansions*, §1, (1.4)
and §2, (2.4)–(2.6). The bookkeeping below lets the two changes of
coordinates depend on the rational lift.

`MeasuredOrbit.Inputs` requires finite local unipotent classes on the
centralizer, elliptic inputs for its coefficient family, and a single raw
function there that both supplies `UnipotentSeries.RawSource` at some
levels and satisfies `MeasuredOrbit.PairDescent` with the ambient raw
function. These are hypotheses on the original data. The centralizer
levels may differ from the levels induced by the bounded representative.

`MeasuredOrbit.rows` works with any two rescalings fixing the regular
labels that supply a `BlockInput`. It assumes the descendant levels and
unipotent raw projection statements, triviality of the central character
on the bounded subgroups outside the set of places, admissibility at the
chosen label, hyperspecial and adelic ambient levels in the component of
the lift, ambient projection over the semisimple class and ambient elliptic
inputs. It gives a nonempty family of complete rows realizing the raw
function in the installed block.

* `RawSource.rescale` and `ProjectsOver.rescale` use invariance of raw
  projection under a diagonal basis change. The ambient projection then
  passes to the installed blocks.
* The finite list in `MeasuredBlock.ratios` still represents orbital
  integrals after scaling the ratios inversely. This gives transport for
  every unipotent lift. Normalize the pure representative ratios and choose
  ratios constant on the local component orbits.
* In the distinguished component use the levels induced by the original
  conjugator. Adelicity and the descendant levels hypothesis allow the
  unipotent raw projection to pass to this modified family of levels.
* `MeasuredOrbit.comparison` matches the chosen representative measures.
  Ambient projection now gives row preservation, and `MeasuredSlice.sliceRows`
  supplies completeness and realization.

`MeasuredOrbit.fibreValue_of_inputs` chooses a block by
`MeasuredBlock.normalize`, applies this construction, and uses
`MeasuredOrbit.fibreValue` to cancel the change of coordinates. It identifies
the original projected mass over this rational class with `MeasuredOrbit.value`.
It does not require either rescaled family to belong to a coefficient system.
