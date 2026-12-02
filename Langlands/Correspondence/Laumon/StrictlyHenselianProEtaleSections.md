# Terminal sections at a strictly henselian closed point

`StrictlyHenselianCoefficientSectionsUnitStatement` is the
terminal-sections comparison needed for the nearby vertex of the
specialization sequence in Laumon (1987), (2.3.2), pp. 159–160.
Let `S` be the spectrum of a strictly henselian local ring and
`s : Spec F ⟶ S` a point over its closed point with `F` algebraically
closed. For any condensed commutative coefficient ring `Λ` and
module object `M` on `S_proét`, applying the coefficient-sections
functor to the unit `M ⟶ s_* s^* M` gives an isomorphism of
`Γ(Λ)`-modules.

The germ identifies the global sections of a pro-étale sheaf of
modules on `S` with its stalk at `s`. The terminal pro-étale object
pulls back to a terminal object, so the germ is the unit of inverse
and direct image evaluated there, followed by isomorphisms.
`isIso_terminalSectionsAbelian_unit` transfers this comparison to
abelian sheaves through their equivalence with sheaves of modules
over the universe lift of `ℤ`. The equivalence's comparison with
pullback intertwines the units of the two adjunctions.

For a condensed coefficient module object, morphisms out of the
regular module are naturally the sections of its underlying abelian
sheaf over the terminal object. The unit on module objects has
underlying map equal to the unit on abelian sheaves followed by
direct image of the pullback comparison isomorphism.
`isIso_coefficientSections_unit` uses these identifications to prove
bijectivity of the linear map on coefficient sections.
