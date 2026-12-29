# Two integral models at one ordinary parameter

For ordinary endoscopy with trivial inner identification, fix the two
integral models, a simultaneous realization of the pointed datum on an
unramified quotient, and the pinned dual groups. The structure
`OrdinaryContext.RowModels` records the two full Levi models, their
local Lie families and the comparison data for their unweighted diagram.
It uses the original ambient and endoscopic groups.

`RowModels.nonempty` uses the rational chambers to deduce quasi-splitness.
On the ambient side the weight identification is the identity. On the
endoscopic side `RealizesPointed.endoscopicEquiv` identifies the root
system cut out by the adjusted dual point with that of the endoscopic
pinning. Its weight map is the transpose of the cocharacter identification.
The two action identities of `RealizesPointed` therefore give the
intertwinings needed by `FullLevi.CoordinateModel.nonempty`. The integral
models obtained this way admit comparison families by
`PointedDatum.exists_prescribed_data`.

For a row with toral representative \(Y\), the values of the ambient
characters on \(Y\) define a parameter \(c\) modulo the endoscopic Weyl
group. `RowModels.bases` applies `CoordinateModel.ambientBase_mem` twice.
The restriction to the endoscopic root datum preserves this orbit by
`ParameterRestriction.map_rep`. The projection `ambientImage` passes to
the full ambient Weyl orbit by `PointedDatum.ambientImage_projects`.
Consequently the base points lie in the two specified stable toral
classes.

`RowModels.row` applies `RealizesPointed.row_fibre` and
`IsRowFibre.at_bases` to describe the image of every element stably
conjugate to the row. `classParameters_of_character` supplies the stable
class conditions of `OrdinaryClassParameters`, leaving the evaluation
of the transfer factor on each rational class as an explicit hypothesis.
These constructions use no ellipticity assumption.
