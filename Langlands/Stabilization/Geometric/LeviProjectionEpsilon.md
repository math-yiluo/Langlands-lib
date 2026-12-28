# Stable epsilon maps on local projections

Arthur, *A stable trace formula III*, §3, pp. 39–41, uses products of
local coordinates to give global stable epsilon values. This module
performs the passage from local stable orbital quotients to the stable
quotient of the Levi on the central height domain, allowing several
components. The local indices are distinct projections of global regular
stable classes.

Assume regular coverage by measured places and a Haar family compatible
with the chosen regular lifts. `Values` prescribes the values of a
linear map in the product normalization on joint tuples only.
`unique` recovers every scaled regular stable value by substituting
the projections of the given class. These values separate the stable
quotient. Given a linear representative on the full product with the
prescribed row values, `realization` obtains the map by restriction
and passage to this quotient, using `table_span`.

For the indicated Levi embedding and compatible central data, assume
the distinguished places belong to every indicated set of splitting
coordinates. Assume ordinary local outputs have compact representatives
and distinguished outputs have representatives with the projected
support bound. `auxiliary` uses these lifts and the tensor construction
on the span of the zero tests. `principal` uses the intersection of this
span with the kernel of the product quotient. It requires compatibility
of the quotient on products and vanishing of the ordinary outputs on
the local kernels. Both results give a unique stable map together with
existence of a linear representative in the span of products with one
distinguished place. Uniqueness concerns the stable map alone.

For a product filter eventually in the joint domain, `germ` replaces
the stable table by its prescribed values in the product germ.
`auxiliary_germ` and `principal_germ` then apply the tensor formulas
for geometric functionals. Their conclusions evaluate the constructed
product functional. Identifying a particular singular basis element
with that functional and providing the required local maps remain
separate questions.
