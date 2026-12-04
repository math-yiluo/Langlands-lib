# Independence of the vanishing-cycles maps on the local Fourier stalk

The local kernel of Laumon (1987), Définition (2.4.2.3), printed
p. 163, is extended by zero from the open on which its phase is defined.
Each of the three opens requires a punctured source or a punctured target.
The closed pair is disjoint from these opens, as the uniformizer
vanishes at each closed point and is a unit on the punctured trait.
Consequently the special term of the vanishing-cycles triangle vanishes
after restriction to the geometric closed pair.

The map from nearby cycles to vanishing cycles becomes an isomorphism
after this restriction, by the distinguished triangle. The triangle
morphism of a compatible system identifies the composite of this
isomorphism with the stalk map of vanishing cycles. That composite
depends only on the nearby-cycles map. For Galois action the same
argument uses the triangle pulled back along the special-fibre
automorphism. The automorphism preserves the lift of the rational
point up to the residue automorphism, so the pulled-back triangle
still has zero special term at the point. Applying the point-stalk
transport and taking degree one gives equality of the arithmetic
actions.

The Lean proof isolates three general steps.
`map_triangleHom₃_eq_of_isIso`: two morphisms of triangles with the same
second component have the same third component after any functor that
inverts the second morphism of the source triangle.
`VanishingCyclesMaps.map_map_eq_of_isFunctorial` and
`VanishingCyclesMaps.map_act_eq_of_isEquivariant` apply this to the
triangle morphisms supplied by functorial and equivariant systems.
`VanishingCyclesMaps.map_act_eq_of_isZero` supplies the inverted
morphism at a point where the pulled-back special term vanishes, using
the distinguished pulled-back triangle.
`pointStalkAction_congr` shows that the point-stalk action depends on the
action maps only through their pullbacks to the point. With the vanishing
of the special term (`isZero_localFourierKernel_specialStalk`), these give
`localFourierStalkMap_eq_of_systems` and
`localFourierStalkAction_eq_of_systems`: the local Fourier stalk maps and
arithmetic actions are the same for any two compatible systems.

`IsLocalFourierStalkCanonical ℓ ψ φ` packages both equalities for fixed
data, and `isLocalFourierStalkCanonical` proves it from these two lemmas.
`LocalFourierStalkCanonicityStatement` quantifies this over every
finite field `k`, prime `ℓ` different from its characteristic, additive
character `ψ` and phase `φ`. `localFourierStalkCanonicity` proves it.
No nontriviality of `ψ` is needed. Statements about a single compatible
system, such as `LocalFourierExactStatement` and
`LocalFourierConcentrationStatement`, therefore transfer to every
compatible system.

The special-stalk vanishing for the three phases is `isZero_localFourierKernel_specialStalk`. [The special stalk of the local Fourier kernel](LocalFourierKernelSpecialStalk.md)
