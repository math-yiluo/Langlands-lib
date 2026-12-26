# The scale of a quotient measure on a single orbit

`orbitalScale m n` is a nonzero nonnegative real number satisfying
$m.ν = \operatorname{orbitalScale}(m,n)\,n.ν$ on the left quotient by
the centralizer of a fixed point. This construction compares actual
quotient measures. It is used to interpret equality of the ratios in
Arthur, *A stable trace formula I*, §1, pp. 18–19, (1.4), in the local
transport problem for the component-group sum in *A stable trace formula
II*, §1, pp. 11–13.

## Proportionality

`quotient_smul` treats a closed subgroup of a locally compact second
countable Hausdorff group and two nonzero regular right invariant quotient
measures. Choose a right invariant measure on the subgroup that is positive
on nonempty opens and finite on compacts. The module
`Analysis.Local.NormalSubgroupModularCharacter` supplies the Riesz lift of
integration against the corresponding subgroup averages, valid for any
closed subgroup. Every compactly supported continuous real test on the
quotient occurs as such an average by
`exists_positiveLifting_of_isMulRightInvariant`. Consequently the lifts
are nonzero. They are right invariant and regular, hence positive on
nonempty opens by inversion. Right Haar uniqueness gives a nonzero scalar
between the lifts. Applying the test lifting once more and using regularity
gives the same scalar between the original quotient measures.

For the orbital quotient take the image of left Haar measure under
inversion on the closed centralizer. This works without a unimodularity
hypothesis on either group.

## The normalization determines the measure

`determinesMeasure` applies the scale identity on a height subgroup to two
measures realizing the same orbital ratio. Their orbital integrals agree
on all tests. On a test where the basis distribution has nonzero value,
the common integral is nonzero since the ratio is a unit. The scale is
therefore one. This supplies the uniqueness used by
`LocalDescendant.transport_of_conjugateAt`.
