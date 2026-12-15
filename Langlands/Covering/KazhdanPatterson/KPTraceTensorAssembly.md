# Assembling restricted tensors with scaled units

`KPTraceCoverData.LocalTest` collects the pointwise hypotheses in
`kpTraceTensorFactors` at a single place. Both functions are continuous and
compactly supported, and the covering function transforms by the inverse
coefficient character under the kernel. `localTest_smul` proves these
properties for arbitrary multiples of the tame units using `KPTraceUnitTests`.

`tensorFactors_of_tail` proves that these local conditions and equality with
the two units almost everywhere imply `kpTraceTensorFactors`. On the cofinite
set of tame places the integral subgroup is the prescribed linear level,
and the covering unit has value one on the lifted level and vanishes off the
preimage of the linear level.

`TensorAverages.assemble` allows an arbitrary finite set of places with
`LocalTest` and requires the remaining places to be tame, with the two
units scaled by the reciprocals of the central volumes. For measures and
characters satisfying `TensorAverages` with Borel Haar measures, the lemma
`TensorAverages.unramified` makes these scales one almost everywhere.
This gives the required restricted tensor hypotheses. Orbital matching is
a separate condition.
