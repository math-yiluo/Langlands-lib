# Exponentiating a product of orbital integrals

This statement concerns the first simply connected cover in MW VII.5.9.
It isolates the comparison for **one** product of tests. Its source is the passage
to exponentials in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VII.5.8–9, pp. 828–833, especially p. 831. For the measures and
local comparison see vol. 1, III.5.2 (5)–(6), p. 367. Compare V.4.1, pp. 528–529,
for the central-variable correction, which disappears in the simply connected
case of VII.5.9. The statement below is a derived step spelling out this passage
in the coordinates of `Nonstandard.Presentation` and `CoveringChart`.

## Local hypotheses

`Window` gives an injective piece of the exponential, equivariant for rational
conjugation on an invariant domain. The exponential satisfies `IsLieExponential`
there. Logarithms in the domain of points in each compact group set must lie
in some compact Lie set. No conditions are placed on its values off the domain.

For the prescribed common parameters `G`, `Atlas.small` requires `InRange` at
all sufficiently small parameter values at each place. The entire stable toral
class must be in the domain. Its exponential image must be the full geometric
conjugacy class on rational points of a strongly regular element, using the
identity twist. The two half-discriminants must be positive and constant on the
class, and the given quotient measures must be σ-finite. These are hypotheses
on the local exponential and measured rows, including at real places. The
mere existence of parameters vanishing exactly on the nilpotent cone would
provide no control at infinity.

## Ordinary group data and normalization

`Transversal` requires a complete list without rational repetitions in a
regular stable group class, with the rational centralizers of the given Lie
representatives. For such a list on the exponential graph, `Atlas.rows` requires
an index satisfying `Indexes`. This is a realization hypothesis on the abstract
coefficient input. It specifies the stable row as a sum of singletons, one per
tuple of rational representatives, and the ordinary orbital form of each
singleton as an integral of the actual group test. The finite sum retains
multiplicities. The hypothesis involves no extension of Lie tests or comparison
of integrals. The chart's faithful linear realization alone would not determine
these orbital forms or even ensure a nonempty stable index type.

Write $K_a$ for `R.C.reference a` and $dg_a$ for `R.D.dg a`. The Lie row has
measures $dV_a,dt_a,dq_a$ on the Lie centralizer, group stabilizer and left
quotient, respectively. `Orbit.exponential` relates the first two by the
exponential, and `Orbit.quotient` uses $dg_a$ and $dt_a$. Equality of stabilizers
lets the ordinary group integral use that same $dq_a$, with integrand evaluated
at $g^{-1} y g$ for a representative of the left coset. `Indexes` uses the
product of these quotient measures. The chart takes $K_a$ to have volume one,
so `weight` includes the inverse $dg_a(K_a)^{-1}$ with $dt_a$ held fixed.

For $y=\exp Y$, `groupRoot` is $|\det(1-\operatorname{Ad} y)|_a^{1/2}$ on the
quotient by the fixed space. `orbitFactor` is $|\det(\operatorname{ad}Y)|_a^{1/2}$
on the quotient by its kernel. Both use `Local.modulus`, including the squared
absolute value at complex places. The local multiplier is

$$
  \frac{\operatorname{groupRoot}(y)}{dg_a(K_a)\,\operatorname{orbitFactor}(Y)}.
$$

The formula keeps the discriminant ratio at infinity. Each reference compact
has nonempty interior. Together with positivity on the regular classes this
makes the ratio a unit.

## Conclusions and scope

`Atlas.points` exponentiates the existing Lie representatives. `Atlas.index`
selects an index when `Indexes` holds and uses the supplied fallback otherwise.
`Atlas.scale` takes the ratio at a point of the nonempty source class, using
one if the ratio vanishes. `CoveringExponentialStatement` asserts `Matched`
eventually in `boxes G`. Thus the actual list is a transversal on the graph,
the selected index represents it, and the multiplier has the displayed value
at **every** listed representative. There is no injectivity requirement on the
assignment of indices.

Assuming compact support of every realized ordinary test, `Atlas.Products`
asserts that for each `R.C.Extends f φ`, the stable group evaluation of this
same `φ` eventually equals the product of the scaled stable Lie evaluations
of this same `f`. The boxes allow independent local parameters and may depend
on the extension. Compact support allows one to control the pullback equality
near the nilpotent cone uniformly along the relevant orbits. The statement
specializes this assertion to `Model.coordinates.Products` for a descended row,
with the prescribed `G` unchanged. Construction of local windows and the raw
ordinary data, decomposition into products, and comparison across covers are
outside the statement.
