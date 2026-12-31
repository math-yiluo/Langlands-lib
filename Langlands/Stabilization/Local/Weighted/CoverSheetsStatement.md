# Quotient integration with the Levi multiplicity

`CoverSheetsLaws` is the change of variables in the proof of the lemma of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
III.3.3, pp. 348–350, written on a quotient by a Levi stabilizer. This
combines the two integrations on p. 349 into one. The multiplicity of
III.3.1 then appears explicitly.

Let `H` be a subgroup of the Levi containing the central factor and `T`
its image in the group. In the application `H` consists of rational
points of the neutral centralizer in the Levi. The double-class numbers
for these two subgroups are equal. Representatives `U` for the full
covering image in the Levi index the pieces in the ambient quotient.
`SheetMeasures` specifies the measure comparison for the maps on
quotients induced by \(x\mapsto q(x)u\).

The function `f` on the ambient quotient can include the test function
on the orbit and the Arthur weight. It is assumed integrable before
inserting the character. The function `g` includes the character, with
value zero if it is nontrivial on `T`. Each `φ u` is the pullback of `f`
along the corresponding map. All these functions are integrable, and the
integral of `g` divided by the Levi double-class number is the average of
the integrals of `φ u` with coefficients \(\omega(u)\). Thus the same
factor as for a measured generator of the Levi occurs on passing to the
ambient weighted integral. This calculation takes the weight comparison
as part of the identification of the pullbacks.
