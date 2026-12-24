# Product coordinates for finite KP tests

Let $C$ be KP trace cover data for $\mathrm{GL}_{r+1}$ with parameter $c$.
Choose a nonempty finite set $V$ of finite places with tame complement and
local splitting data at the places in $V$. The construction extends the
coordinate argument in `KPJointCoverCoordinates` and the covering tensor
argument in `KPJointTensorPullback` to this rank and parameter.

`KPTraceCoverData.selectedCoverMap` maps the product of the outside lifted
levels and the selected twisted local covers to the finite adelic cover. It
uses `traceLocalEquiv` on selected coordinates and descends the resulting
restricted product by `traceFiniteMap`. On a selected single coordinate
this gives the twisted adelic embedding.

The image consists of elements with integral linear coordinates outside
$V$. For the reverse inclusion, lift the linear coordinates by their
sections, then correct the coefficient at any one place of $V$. The
outside condition defines an open restricted product box. The outside
levels form a compact product by tameness. Properness now follows from
`kpJointOpenProduct.proper_of_coordinates` because each selected coordinate
is controlled by a finite covering projection after the homeomorphism
`traceLocalHomeomorph`. These facts yield `selectedCoverProduct`.

`selectedCoverFactors` transports local functions on the selected covers
and inserts `kpTraceTailUnit` elsewhere. For anti-genuine functions,
`selectedCoverCovariance` checks the inverse coefficient character by
transporting the roots of unity at selected places and using covariance
of the unit at all other places. `selectedCoverGenuine` extends the family
at infinity by auxiliary units and verifies the restricted tensor condition.

`selectedCoverPullback` shows that the resulting `finiteCoverTensor` vanishes
off the image of the product and pulls back to the product of the selected
functions. Indeed a nonintegral outside coordinate kills its own factor,
and only finitely many factors can differ from one on a section lift.
On the image, restricted tensor descent absorbs the central coefficient.
All factors outside the selected set are one there, including the auxiliary
factors evaluated at the infinite identities.
