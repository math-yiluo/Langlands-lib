# Infinite tests with an independent finite level

The complementary products in Arthur §7.4 and Mok §8.4 leave the infinite
places outside the variable finite packet tests. `OutsideInfinityStatement`
is an internal construction of functions for that factor. It applies to
ordinary Hecke data for a connected reductive group with trivial central
subgroup. `Late.archTests` is the span of the joint infinite slices of
ordinary Hecke functions, with the identity symmetry at every place.

Each joint test is continuous and compactly supported. `Late.withLevel`
multiplies its pullback by the indicator of any open subgroup of the
finite adelic group. The result is adelically smooth and has a Hecke
bound. For a compact open subgroup it belongs to the global Hecke space.
Allowing a noncompact open subgroup in the first two assertions permits
separate tests to be inserted in some finite directions later.

There is a nonnegative continuous compactly supported real function with
value one at the identity whose complexification belongs to `archTests`.
For every nonidentity point there is a continuous real multiplier
separating that point from the identity and preserving `archTests`.
These are the two properties used for the [approximation by
multipliers](OutsideMultipliers.md).
