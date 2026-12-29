# Descent of a family of bundles to finite type parameters

`Langlands.Ngo.Hitchin.BunSpreadingStatement` concerns a separated finite
type scheme `X` over a field `k`. The finite type hypothesis is expressed
by `QuasiCompact X.hom` and `LocallyOfFiniteType X.hom`. Let `G` be a
smooth affine group scheme on `X` and `W` an affine scheme over `k`.
For every `G`-torsor `P` on `W × X` the assertion gives a scheme `V`
locally of finite type over `k`, a map `f` from `W` to `V` over `k`, and
a torsor `R` on `V × X` whose restriction along `f` is isomorphic to `P`.
The statement only asks for existence, without uniqueness or any specified
model for `V`. It allows noncommutative groups and arbitrary dimension.

## Origin and use

This is the object part of approximation for the bundle groupoid `Bun`.
Write the coordinate algebra of `W` as the filtered union of its finitely
generated `k`-subalgebras. The geometric argument for spreading uses the
finite presentation of the torsor over the family. It is affine by
`Bun.affine` and locally of finite presentation by `FppfTorsor.lfp`.
Descend it and its action to a finite stage, then descend the action
identities, the inverse to the torsor comparison and the smooth cover
property. These are the reasons to expect the statement, which this
module formulates without proving it.

The application to `ExtensionPresentationStatement` concerns the size of
a chart `U` giving a smooth presentation of the bundle stack. Restrict
its bundle to an affine open `W` in `U` and take `V`, `R` as above. The
isomorphism factors the open immersion `W → U` through the point fibre
of the chart over `R`. This fibre is smooth over `V`. The first map out
of `W` is locally of finite type because the composite is, so `W` is
locally of finite type over `k`. This argument requires no finiteness
assumption on `U` at the outset.
