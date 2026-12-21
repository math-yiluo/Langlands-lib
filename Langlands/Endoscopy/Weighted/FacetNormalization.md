# Inherited normalization of split Lie charts

`Chart.NormalizedBy w` allows the words `w` to belong to a larger root
system on the same torus. It requires an actual chart using those words
and a closed inclusion identifying the present chart with the restriction
in geometric coordinates. Thus two fields can refer to one system of
words even when the simple roots of the smaller group have changed.
The ambient chart need not carry a descent table for this definition.

`FromWords.normalizedBy` uses the identity inclusion. In `Restricts.refl`
the differential of the identity is the identity and inserting no new
roots leaves the coordinate function unchanged. `Restricts.trans` composes
the closed inclusions, the witnesses matching torus points and the
character equalities. For the differential, `Lie.targetMapLinear_comp`
reduces the comparison to `insertRoots_trans`, proved at each root by
checking membership in the intermediate set. Consequently
`NormalizedBy.restrict` keeps the same words through a further restriction.

This is a compatibility condition derived from the split Lie description
of Waldspurger, `waldspurger-endoscopie-changement-caracteristique-preprint`,
§2.3, for the subsystem comparisons in
`waldspurger-2009-changement-integrales-ponderees`, §§4.1 and 6.1.
Retaining the actual word vectors fixes the signs on the surviving root
lines, which the valuation inequalities alone would leave undetermined.
