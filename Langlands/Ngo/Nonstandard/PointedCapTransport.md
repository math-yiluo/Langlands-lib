# Pointed freeness from local monodromy and transport

The induction on supports in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §§7.6–7.7, uses the larger supports to control the other rows in
the filtration at a generic point. In the setting of Theorem 7.8.3 the
induction can be indexed by supports meeting the indicated open.

`PointedCapTransport` describes the geometric input for that step. It
uses one perverse splitting, stalk coordinates at all the selected
points, and actions which are the corresponding support blocks and lower
perverse degree. For each strict inclusion $i<t$ of supports meeting the
open, it requires [row specialization](RowSpecialization.md) for the
summands of $t$, in ordinary degree $-\dim t$ at the larger generic point
and all ordinary degrees at the smaller one. This specifies the
semisimple monodromy, locally split inclusion and endomorphism maps
preserving cap products.

`pointedFreeAction_of_transport` assumes the cap row, filtration and
support geometry statements, the support parameters and generic points,
a split perverse setting with support summands, the indicated ranks,
local cap lifts and freeness of the total stalks over the exterior
algebras. It obtains finiteness of the total stalks from boundedness.
The partition and concentration results give the hypotheses for the cap
rows on the full support set. Their lowering and block identities allow
application of `PointedCapTransport` in exactly these coordinates.
For each strict pair, `HasRowSpecialization.free` transfers freeness
from the distinguished row of $t$ to its rows at $i$. Reindexing the
layers along the upper interval equivalence and using the nonzero
distinguished rows gives the input to `SupportParameters.pointedFreeAction`.

The conclusion supplies the pointed free action under these hypotheses.
The construction of the cap lifts and of the local systems and maps in
`PointedCapTransport` is still required in a geometric application.
