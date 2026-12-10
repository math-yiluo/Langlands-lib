# Reduced-norm surjectivity over a nonarchimedean local field

`local_reducedNormUnits_surjective` proves that every unit of a
nonarchimedean local field is the reduced norm of a unit of a
finite-dimensional central simple algebra over that field.
`localReducedNormLift` chooses a preimage, and
`localReducedNormLift_spec` gives its reduced norm.

For a division algebra of reduced degree \(d\), take an unramified
extension of degree \(d\). The order of the Brauer class divides \(d\), so
the local invariant shows that this extension splits the algebra.
`embeddingOfSplitOfReducedDegree` embeds the extension as a maximal
subfield. The reduced norm on that subfield equals the ordinary field
norm by `reducedNorm_eq_field_norm`.

The reduced norm of a division-algebra uniformizer has normalized
order one by `ordD_uniformizer`. Dividing the desired field unit by the
corresponding power of this reduced norm gives an element of order zero.
The unramified norm-image criterion
`mem_normSubgroup_iff_of_localUnramified` lifts that element to the
maximal subfield. Multiplying by the uniformizer power then gives the
original norm.

For a general central simple algebra, use an Artin–Wedderburn chart
over a central division algebra. Put the division-algebra lift in
one diagonal entry and put \(1\) elsewhere.
`matrixReducedNorm_diagonal` computes its norm, and
`reducedNorm_one_tmul_algEquiv` transports the identity through the
chart.
