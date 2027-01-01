# Transport of the adjoint action and invariant parameters

`coordNorm` gives each finite dimensional space the maximum norm of its
coordinates in a basis. It is ultrametric when the field is. For a linear
identification with the rational Lie algebra, `action` transports the
adjoint group action to these coordinates. Linearity gives the scalar
commutation law, and each operator is continuous in the module topology.
`centerPointwise` uses the pointwise invariance of the center proved in
`NullTripleProof`.

`parameters` takes all continuous invariant scalar functions on the rational
Lie algebra as coordinates of a single map into a product of copies of the
field. This map is continuous and invariant coordinate by coordinate. Its
fiber over the value at zero therefore maps into `LieTrace.NullDirection`.

In `small`, the adjoint action in coordinates depends continuously on the
group element in operator norm. Indeed in finite dimension this follows from
continuity on each vector. Near the identity its difference from the identity
has norm at most one. The ultrametric inequality then bounds the norm of
each transformed vector by its original norm.

`subseries` chooses a continuous linear left inverse of the subalgebra
inclusion and applies it to `adjointSeries`. The inclusion intertwines
brackets and hence all powers of the adjoint operator. The resulting series
therefore has the prescribed terms and sum in the subalgebra.
