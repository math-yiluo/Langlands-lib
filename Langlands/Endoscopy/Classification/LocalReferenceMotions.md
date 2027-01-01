# Product tests from connected point motions

This is an internal geometric criterion for the reference tests used in
the co-tempered comparison of AGIKMS §5.4 (pp. 102–103), with the
ordered matching convention of §1.6 (pp. 21–22).

`ReferenceData.Motions` takes three actions on the connected tests in
the measured chart. Their class maps are defined by the ordinary
matching data, as in `Datum.geometricAction`. Each factor motion must
lift separately on points. In the rectangular case every ambient
motion must have product form. In the exchange case one specifies the
identification from the negative group to the positive group, its
compatibility with the two actions and a motion inducing interchange.
For each ambient motion a fixed pair of factor motions must give the
answer pointwise, possibly interchanged. When all three groups act
trivially on classes, `trivialMotions` constructs these actions from
the three top projections and the triviality proofs.

`Motions.tensor` pulls a tensor back along the ambient motion and
evaluates it pointwise. The two separate lifts therefore give the
independence required by the averaging argument. In the rectangular
case `products` identifies all translates this way. In the exchange
case the interchange takes the tensor of two identified tests to
their transpose. For a square, the two possible orders of the
pointwise values give the same product by commutativity. These are
exactly the comparisons for `ReferenceData.exchange`.

`atRow` uses the trivial endpoint of the given packet table and the
identification of the installed atlas table with the requested one.
It transfers the result by `row_productTests`. Finally,
`LocalSystem.rowProducts_of_motions` applies it at each component of
each parameter in the bounded tempered and co-tempered overlap.
The measured entries, point actions and table identifications in that
range remain explicit inputs.
