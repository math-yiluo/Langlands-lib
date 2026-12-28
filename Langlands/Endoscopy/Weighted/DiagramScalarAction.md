# Passing the logarithmic action to the dual torus

This module derives a compatibility used in the reflection calculation for the normalization comparison of Mœglin–Waldspurger I.6.3 (13), p. 164. It applies to two absolute tori for the same root datum and a morphism of their complexes with a scalar map compatible on absolute generators.

`ScalarMap.eval` and `ScalarMap.character` extend the two generator identities to the coroot and root lattices by induction on the integral span. Addition gives multiplication, and the integer scalar step uses preservation of integer powers.

`ScalarMap.acts` transfers the two lattice action identities for a given group element. In degree zero it lifts a scalar by surjectivity of the scalar map and applies equivariance of the morphism. In degree one it lifts a point through the degree-one map, assumed surjective, and uses equivariance on characters. Surjectivity in degree zero is unnecessary for this argument.

For an exponential compatible with the signed coordinates, `coroot_power` and `root_power` give the corresponding coordinate formulas on the target whenever the source coordinate uses an integer power of a lattice evaluation. Each proof uses just the surjection relevant to its degree.

`AbsoluteTorus.PowerCoordinates` records both formulas at one signed index with separate exponents. `ScalarMap.powers` transports this pair with the same lattice vectors and exponents.
