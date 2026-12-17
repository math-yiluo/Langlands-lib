# The local character in cocharacter coordinates

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§1.6–1.7.1,
pp. 15–16, uses a point κ of the complex dual torus fixed under the
cameral action. The coefficient of an orbit in Definition 1.7.1 is the
value of the corresponding character at the orbit invariant. This module
states the change of coordinates that relates this character to local
torus duality.

Let F be a nonarchimedean local field, K its separable closure and T a
torus over F. Choose a Galois-equivariant integral isomorphism L from Y
with action ρ to the geometric cocharacter lattice of T. In these
coordinates a fixed point κ is a multiplicative character of Y with
values in the complex units. `IsKappaCharacter F K T L κ χ` asks for a
Galois-fixed point ξ on the intrinsic dual torus with ξ(Lν) = κ(ν) for
every ν. For every class x and unit v, χ(x) = v must be equivalent to
`HasTorusValue F K T ξ x v`. This pins down the normalization by the
same evaluation cup and local invariant as for intrinsic torus duality.

`KappaCharacterStatement` is conditional on `TorusDualityStatement`.
It states that there is a unique isomorphism from the analytic component
group of the fixed points in these coordinates to the complex characters
of continuous H¹ of T which realizes this rule. For each fixed κ it
also states uniqueness and existence of χ. Replacing L by L ∘ q and κ
by κ ∘ q for any integral automorphism q of Y leaves the predicate on χ
unchanged. The latter formulation does not require q to commute with ρ,
so it accommodates a conjugated Galois action after changing a lift.

The statement is derived by transporting the fixed points along L.
The coordinate topology makes this transport and its inverse continuous,
so it induces an isomorphism on components. Surjectivity of q makes the
two coordinate conditions on ξ equivalent. This module states the result
for arbitrary equivariant coordinates and does not construct a cameral lift.
