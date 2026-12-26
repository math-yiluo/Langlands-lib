# Proof of the unitary action properties

The theorem `unitaryAction` proves `UnitaryActionStatement`.

Give $F$ the norm `LocalGalois.localNormedField`, whose topology is the
given topology of $F$ and for which $F$ is complete, and let
$E=F(\sqrt a)$ carry the spectral norm of
`LocalField.FiniteExtension.normedField`, a normed $F$-algebra. As a
finite dimensional normed space over the complete field $F$, $E$ has its
$F$-module topology (`isModuleTopologyOfFiniteDimensional`), and so does
the matrix algebra $A$ of size $n$ over $E$ (`isModuleTopology_matrix`). Conjugate transpose is the $F$-linear map
`UnitaryLowerRank.sigma`, hence continuous. By `unitary_mem` the group
`groupOf (conjugation a) n` is the subset of the units of $A$ cut out by
the closed condition $g^*Jg=J$, where $J$ is the signed antidiagonal
matrix.

The action `unitaryAdjoint` is conjugation, so `AdjointTopology.properties`
applies to this closed subgroup acting on `lieSpace a n`. Its only
remaining hypothesis, right invariance of Haar measures on the stabilizer
of $0$, is the first clause of `unitaryOrbit` (the proof of
`UnitaryOrbitStatement`) at $x=0$.
