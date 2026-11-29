# Rational conjugation and root transport for Siegel setups

Borel–Tits, *Groupes réductifs*, Théorèmes 4.13(b) and 4.21 give the rational conjugacy
underlying this comparison. `exists_siegelParabolicTorusConjugacy` applies
`minimalParabolicConjugacy` first, then applies `minimalParabolicSplitTorusConjugacy`
inside the target minimal parabolic. The product of the two rational points induces
isomorphisms of the minimal parabolics and their maximal split tori. The inclusion
squares use `innerIso_hom_comp`, the naturality of inner conjugation under group
homomorphisms.

Each algebraic Siegel setup identifies its positive ambient roots with the relative
roots of its minimal parabolic. `siegelPositiveRoots_image` transports those relative
roots by `relativeRoots_image_of_transport` under the commuting torus square.
`siegelSimpleRoots_mem_iff` uses the additive bijection of character lattices to
preserve and reflect indecomposability in those positive root sets.

`exists_siegelDerivedTorusIso` transports the derived group using
`IsDerivedSubgroup.mapIso`. The transported and target maximal split tori of the
derived group both lie in the target ambient split torus, so their test-scheme points
commute. `IsMaximalSplitTorus.exists_factor_of_commute` factors the transported torus
through the target torus in the derived group. Maximality makes this factorization an
isomorphism. Cancelling the target ambient torus inclusion gives the square relating
the two derived tori to their ambient tori.

Mœglin–Waldspurger I.2.1 and Delorme 2023, (2.3), describe Siegel domains using a
positive torus and simple-root inequalities. `exists_siegelSetupChamberTransport`
applies the derived-torus isomorphism to the intrinsic positive subgroup and uses
`normCharacter_pullback` to identify the norms of corresponding restricted roots.
This preserves the chamber at its original threshold. The positive root bijection
reindexes the modulus product, and `weightSpaceTransportEquiv` identifies the Lie
weight spaces so that their finranks agree. Functoriality of the adelic point maps
identifies the ambient image of the new positive coordinate with the conjugate of
the old one.
