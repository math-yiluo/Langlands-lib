# Characters in a cameral frame

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§1.6–1.7.1,
pp. 15–16, uses the fixed points of the dual torus for the action
associated to a cameral lift. `CameralCharacterStatement` specializes
local duality to `Ngo.ToralTwist.CameralTorus` over a nonarchimedean
local field. It assumes torus duality, its expression in equivariant
coordinates (`KappaCharacterStatement`) and existence of lattice charts
(`Ngo.CameralLatticeStatement`).

The data include a frame s and a lift x over a separable closure, and a
homomorphism π from the absolute Galois group into the semidirect product
of the Weyl group with the twisting group. For each σ, restricting s
and x along `fieldMap σ` must give the frame and lift moved by π(σ).
This hypothesis records the actual monodromy of this choice. There is
no restriction to unramified extensions.

For a root datum automorphism t, the coweight map goes in the opposite
direction to the weight map. `cocharacterAction` therefore uses its
inverse. The representation τ in the statement uses this construction
on the composite of π with `Ngo.weylLift`. By `LatticeChart.galois_cochar`
it is the action transported to Y by any chart L at s and x.

The conclusion gives existence of such charts and, in each one, the
unique isomorphism from components of `fixedDual τ` to characters of
continuous H¹ of the cameral torus characterized by `IsKappaCharacter`.
Each fixed κ determines a unique character χ. For a change of frame
and lift by q, charts also exist at the new pair. In every such chart
the predicate defining χ is unchanged when one replaces κ by
`changeParameter (weylLift a q) κ.val`. This is precomposition by the
same inverse coweight map that occurs in `LatticeChart.cochar_change`.
These two chart identities explain the specialization of equivariant
coordinate duality. The statement takes the cameral torus, the frame,
the lift and their monodromy as data.
