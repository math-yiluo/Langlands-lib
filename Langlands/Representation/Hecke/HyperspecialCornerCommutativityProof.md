# Commutativity of the unramified Hecke algebra of a hyperspecial subgroup

`Langlands.Hecke.hyperspecialCornerCommutativity` proves
`Langlands.Hecke.HyperspecialCornerCommutativityStatement.{u}`. For the hyperspecial subgroup
given by the integral points of the model in the statement, convolution of bi-invariant
Schwartz–Bruhat functions is commutative for every Haar measure on `G(F)`. This is
Getz–Hahn, *An Introduction to Automorphic Representations* (2024), Theorem 5.5.2
(printed p. 147, PDF p. 162).

The Lean proof applies `hyperspecialCornerCommutativity_of_cartan_of_torusInversion` to
`Langlands.BruhatTits.Cartan.hyperspecialModelTorusCartan` and
`Langlands.GroupScheme.IntegralModel.hyperspecialTorusInversion`. The second theorem supplies
a continuous automorphism of `G(F)` preserving the hyperspecial subgroup and inverting the
points of a maximal split torus of the model. The first gives Cartan representatives in that
torus. The reduction proves that the automorphism preserves the given Haar measure and sends
each element into the double coset of its inverse, so Gelfand's criterion makes the corner
commutative. [Proof of the reduction](HyperspecialCornerCommutativityReduction.md)
