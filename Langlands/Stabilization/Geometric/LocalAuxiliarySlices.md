# Varying the compact input with auxiliary height

This module derives a local interpolation step for Arthur, *A stable trace
formula III*, §3, pp. 28–29 and 37–39, in particular (3.2′) and its
extension to singular arguments. A family `q` supplies a compact source
class in `S` at each auxiliary height. The family can later be obtained by
projecting heights and slicing a test of fixed central character.

`heightPart b` is the transpose of the clopen cut at height `b`. On a
distribution supported at one semisimple parameter it is the identity if
the heights agree and zero otherwise. This follows by testing the cut on
germs. A stable geometric distribution has finite semisimple support.
Decomposing this support into singletons and using finiteness of the
orbits above each singleton proves that the cut preserves `stableGeom`.
Its restriction is `stablePart`.

The regular value `rowAt` evaluates the weighted distribution `I` on the
input at the height of the argument. Assume `GermsOn` for compact inputs
on a regular locus `Ω`. Near a parameter `c`, the height is constant, so
one compact germ works there. Adding the corresponding slice of a given
almost compact correction gives a local representative for the corrected
row. Under a compact bound on the nonzero values of the selected rows,
`glue_slices` glues these representatives to a single compact class.

Suppose also that `Ω` separates the stable classes and an almost compact
class `u` agrees with `rowAt` there. For each stable geometric `δ`,
`extend_slices` gives
\[
  \delta(u_b) = I(\operatorname{heightPart}_b\delta)(q_b).
\]
On one semisimple fibre, both sides vanish at a different height. At the
matching height, separation identifies the germ of the slice with the
compact germ. Linearity extends the equality to the full distribution.
Taking a regular evaluation for `δ` yields `extend_regular` on all rows.
