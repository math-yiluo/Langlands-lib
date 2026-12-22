# The unipotent factor in the neutral centralizer

Waldspurger, *L’endoscopie tordue n’est pas si tordue, intégrales
orbitales*, manuscript of 15 May 2006, §5.4, p. 60, places the unipotent
factor of a compact element in the connected centralizer of its torsion
factor. This is the input for logarithmic descent in the setting of
*À propos du lemme fondamental pondéré tordu*, §5.4, pp. 151–152.

`DiagramJordan.Centralizer` specifies the automorphism of the endoscopic
group over the ground field by its action on geometric points and takes
a representative of the neutral component of its fixed group. Existence
of the automorphism is separate. The result `Centralizer.lift` assumes
`WaldspurgerGroupBound` on the endoscopic group itself. It provides
reductivity of the neutral group and a rational topologically unipotent
point there whose image over the separable closure is the original
unipotent factor. `Centralizer.neutral` records the consequent range
membership for the adjoint torus argument.

First use `GaloisPoint.rationalFixedHomeomorph` over the separable closure.
The field map is an isometry for the spectral norm. Thus `twistRationalMap`
embeds the rational points into the geometric points. Galois fixity gives
a rational preimage, and the embedding reflects convergence of the
iterated residue-characteristic powers to one. Coefficient extension
commutes with the maps of groups in the construction.

If a power of the torsion point is one, the same power of conjugation is
the identity on all geometric points. Smoothness gives reducedness, and
`SplitExistence.ext_of_extPoints` gives equality of the two morphisms.
Commutation of the factors now shows that the rational preimage is fixed
by this finite-order automorphism. Apply `primeToFixed` with the same
prime-to-residue-characteristic exponent. Map the resulting rational
lift back to geometric points by naturality.
