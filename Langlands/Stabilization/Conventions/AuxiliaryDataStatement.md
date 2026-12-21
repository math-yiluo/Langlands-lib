# Statement: Arthur's auxiliary data and test functions in the Library's framework

Module `Langlands.Stabilization.Conventions.AuxiliaryDataStatement`, over the definitions of
`Langlands.Stabilization.Conventions.AuxiliaryData`. This file states the comparison and does
not prove it.

Sources: Arthur, *The endoscopic classification of representations*, 2013
(`arthur-2013-endoscopic-classification`), §3.1, p. 123, and §3.2, pp. 131–133;
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, 2016
(`moeglin-waldspurger-2016-twisted-stabilization-1`), I.2.1, p. 27, and I.2.4, p. 34.

## Origin

Arthur's auxiliary datum (§3.2, p. 131) and Mœglin–Waldspurger's (I.2.1, p. 27) are both a
central extension of the endoscopic group by an induced torus with an `L`-embedding. They
differ in one respect. Mœglin–Waldspurger let the auxiliary space `G̃'_1` be a twisted space
à torsion intérieure over `G'_1`. Arthur (p. 132) recalls that in general Kottwitz–Shelstad
replace the stable space of the auxiliary group by a twisted one, relative to an inner
automorphism `θ̃'` of `G̃'` over `F`, and assumes, as a condition on `G`, that the auxiliary
datum can be chosen for each `G'` with `θ̃'` trivial; his auxiliary space is then the group
`G̃'` itself. The
Library's `Langlands.Endoscopy.SimultaneousTransfer.Auxiliary` follows Mœglin–Waldspurger: the
upstairs twist `φ` is required to be geometrically inner (`Auxiliary.innerUp`, with
`GeometricallyInner φ` meaning that `φ` becomes an inner automorphism over an algebraic
closure). The first part of the statement says that Arthur's choice `φ = id` meets this
requirement.

The second part concerns the test functions. Both sources take functions compactly supported
modulo the central torus (`moduloCenterTestSpace`), while `Auxiliary.testSpace` bounds the
projected support in `H(F)` by a compact set. The two conditions agree when the projection
`J(F) → H(F)` is surjective and open with kernel `C(F)`; these are the fields `surjective`,
`openMap` and `kernel` of `Auxiliary.Action`.

## The statement

`ArthurAuxiliaryStatement` is the conjunction of:

1. for every field `F` and every group scheme `J` over `F`,
   `GeometricallyInner (Iso.refl J)`;
2. for every nonarchimedean local field `F`, affine group schemes `H` and `J` over `F` with `J`
   locally of finite type, automorphisms `θ` of `H` and `φ` of `J`, every auxiliary datum
   `E : Auxiliary θ φ` for which an `E.Action` exists, and every character `χ` of `C(F)`:
   `moduloCenterTestSpace E χ = E.testSpace χ`.

With part 2, the Library's identification of test spaces under a change of auxiliary data
(`Langlands.Endoscopy.SimultaneousTransfer.Transition.testEquiv`, Mœglin–Waldspurger I.2.5),
whose source and target are `Auxiliary.testSpace`, applies to the spaces both sources use.
