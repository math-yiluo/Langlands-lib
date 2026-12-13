# Comparison of the unitary chart with the quadratic similitude chart

`unitaryCMChartComparison` proves `UnitaryCMChartComparison`. For every
place of the real subfield above the rational prime, use `cmCoordinates`
to extend the local similitude model by its own quadratic coefficient
algebra. The identification of this algebra with the original coefficient
product is the identity. Its generator is the chart conjugation. The place
labels and coefficient identifications come from the finite place tower.

On the base side, identify each multiplier kernel with the corresponding
unitary group, undo the grouping by real-subfield place, and apply the
inverse chart isomorphism. The resulting matrices agree componentwise with
the given matrix units. On the extension side, projection onto the first
copy of the doubled algebra identifies each kernel with a linear group.
Exchanging the copies becomes the inverse-adjoint twist. The two product
maps preserve the levels, and separability is tested on the same matrices.

For a regular base point, `UnitaryChartConjugacy` identifies both geometric
relations with conjugacy in the linear group. Regrouping gives one conjugacy
condition per place. All base multipliers are one, so this gives precisely
stable conjugacy in the relative model. For the norm relation, use the
compatibility of regrouping with the twisted norm and the quadratic kernel
norm formula. These identifications implement the comparison of associated
elements in Clozel (1990), §6.1, pp. 282–285.
