# Trace data from realized local actions

`SliceProductsStatement` gives the `OccurrenceModel.PacketProducts` data
for one parameter space of a `SliceFamily`. Work over a number field with
an affine, locally finite type `HeckeStage` whose levels cover compact sets.
Assume `SliceFactorsStatement`. Fix a symmetry, an occurrence model, and
`AdmissibleFactors` for its local indices and distinguished subsets. Use
one initial finite set for the factors, the family and the normalized
`AdelicHaarFactors` with groups `sliceUnits`.

Suppose every restricted occurrence has the specified `Realizes` witness
for its action on the symmetric Hecke module. At any index $j$ with
`OnSlice` data, take the given continuous table at infinity. For a finite
place $p$ and local occurrence $a$, take the operator trace of the local
integral of the fixed finite test $v_{j,p}$ on $a$. With these choices,
`PacketProducts` holds for the displayed places, tests and generators at
$j$. The finite trace identity is required only for $p$ in the displayed
finite set. Outside it the local operators are projections or zero.

This is an internal step in comparing products of local characters for the
restricted modules of Arthur, *The Endoscopic Classification of
Representations*, §1.5, pp. 45–46, and Mok, arXiv:1206.0882v5, §2.5,
pp. 34–35. It establishes no weighted spectral identity.
