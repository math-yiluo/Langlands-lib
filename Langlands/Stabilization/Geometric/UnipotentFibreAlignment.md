# Assembling matched fibres at the Weyl positions

For the reindexing of the geometric sums in Arthur, *A stable trace
formula I*, §7 (7.3)–(7.4) and §10, pp. 139–140, this construction
separates classification of positions from transport of their labels.

`OrbitPositions.FibreMatch` uses a reference family of stable labels
for each Levi class. The family is indexed by a possibly infinite set
of marks and the label copies in the orbit data. It requires a
comparison to the distinguished copy at each mark and a matching
to the actual fibre at each selected product or flag position.

`products` and `flags` compose the bijections on labels with the
parameter equivalences of `UnipotentLabelFibres`. For `aligned`, first
use the backward comparison from the position to the reference label,
then the comparison to its distinguished copy, then the forward
comparison at the base product position. The equalities of the labels
after inserting parameters justify each endpoint.

`geometry` inserts these labels into the given weighted positions.
`product_mem` and `flag_mem` prove that a source index occurs precisely
when its position occurs. The reverse implications use surjectivity
of the individual fibre maps. Thus any further exclusion of terms can
be checked on positions alone once the stated matchings are supplied.
