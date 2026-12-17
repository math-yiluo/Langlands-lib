# Rational points of a covering block

For KP trace cover data over a number field $K$, `rationalPowerLift` restricts the given rational splitting to matrices whose determinant is an $n$th power in $K^\times$. Its image belongs to `adelicPower` because the determinant commutes with the place maps. For a block of a positive ambient rank, `adelicBlockInclusion_rationalPowerLift` proves that applying the adelic inclusion to this lifted rational matrix gives the ambient rational splitting of the corresponding block matrix.

The argument uses two properties of powers.

* For any element of a block cover, the image of its $n$th power under `adelicBlockInclusion` equals the $n$th power of any ambient lift of the embedded projection. To see this, represent both elements by restricted families. At each place the inclusion on the full place cover gives a second lift of the same matrix. The two lifts have equal $n$th powers since the kernel is central of exponent dividing $n$. The comparison descends by `adelicBlockInclusion_powerCoverMap`.
* For a field in which $n$ is nonzero and a positive rank, `determinantPowerSubgroup_hom_ext` proves that homomorphisms from the determinant-power subgroup agree if they agree on $n$th powers of arbitrary invertible matrices. Each root generator comes from an $n$th power by dividing its additive parameter by $n$. The Steinberg projection then gives agreement on the special linear group. A diagonal matrix with only one possibly nonidentity entry supplies the remaining determinant. This adapts the argument of `BlockPowerComparison` to homomorphisms defined on the subgroup itself.

For a rational matrix, inclusion commutes with base change to each completion. This permits the ambient rational lift as the lift in the first property, and the second extends the equality to the whole rational determinant-power subgroup.
