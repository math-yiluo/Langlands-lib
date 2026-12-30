# The point basis on the Hecke space of a torus

This is the toral case of the regular orbital coordinates used for Levi
tests in Arthur, *A stable trace formula III. Proof of the main theorems*,
§3, pp. 39–41, (3.10)–(3.12′). The global component index is a subsingleton
and the indicated component is a torus. Use the central character, the
finite set of places containing the infinite places and the chosen maximal
compacts at infinity. The inclusion of central points in the height domain
is recorded explicitly as in `hecke`.

## Point interpolation

`argument` associates to each point the ordinary orbital integral with unit
mass on the singleton centralizer quotient. Every point is regular modulo
the central torus, and `argument_eval` identifies this integral with point
evaluation. For any finite family of points distinct modulo the central
torus, `interpolate` realizes arbitrary complex values by a single Hecke
test. For each index use `RegularArgument.separate` to make the other
values zero and this value nonzero. Multiply by the desired value divided
by the obtained value, then sum over the indices. A singleton family gives
`hecke_detects` at every point.

## Normalization

`heckeBasis` now instantiates the orbital lines of `TorusPointBasis.basis`
on the given Hecke space. `hecke_values` identifies ordinary labels with
nonzero multiples of point evaluations and `hecke_stableSpan` gives the
stable spanning property. The stable kernel of this basis is zero by
construction. Given any simultaneous central offset for each regular
stable class, `hecke_normalization` takes a complete Haar family with
centrally invariant images from `HaarFamily.nonempty_central` and uses
the singleton stable classes and the point values to obtain a compatible
regular normalization at those offsets. This concerns the constructed
point basis on a torus.
