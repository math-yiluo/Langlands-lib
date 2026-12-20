# The connected centralizer in the fibre multiplicity

In *À propos du lemme fondamental pondéré tordu*, §5.4, p. 153, formula
(2) uses the index of the rational points of the connected centralizer
inside the full rational centralizer in the Levi. `DescentConnectedCentralizerStatement`
identifies the denominator subgroup after movement from a chosen matching
representative δ to the point used for descent. The mathematical input
is the connected-centralizer comparison at the beginning of the proof of
§4.4, p. 145, applied within the Levi.

Here `G` denotes the twisting group, which is the Levi in the application.
It is connected reductive over a characteristic zero nonarchimedean local
field with `WaldspurgerGroupBound`. In a realized twisted space of rational
points write ϕ = g⁻¹δg. Its twisted Jordan decomposition has prime-to-p
part ξ and topologically unipotent part u. The automorphisms α and β
realize the adjoint actions of ξ and the **original** δ. The smooth
affine group A represents the full fixed group of β. The connected
fixed group of α is represented by k from D to G. Assume u has logarithm
Y in D in a stable toral class with regular coordinate over the algebraic
closure. Regularity is used so that the whole stabilizer of Y in D is a
torus, as in `RegularToralStabilizerStatement`.

The group map e and injective twisted point map l intertwine conjugation
with an ambient twisted space E. Write C for the image under e of A⁰(F)
via its inclusion and N for the corresponding image of D(F). The result is

$$e(g)^{-1} C e(g) = Z_E(l(ϕ)) \cap N.$$

The centralizer on the right denotes the full stabilizer for the ambient
action. The use of `identityComponentι` on the left takes the algebraic
identity component before passing to rational points. This is the
comparison in `SurvivingClasses.connected` when the target is a descended
representative and N is the rational neutral centralizer of its prime-to-p part.
