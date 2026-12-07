# Additive adelic Haar measure of covolume one

`Langlands.Covering.GenuineAutomorphic.adeleCovolumeHaar K` is a measure on the Borel
σ-algebra of the additive adeles of a number field `K`. It is Mathlib's additive Haar
measure scaled by the reciprocal of the mass of `adeleCovolumeDomain K`, the selected
fundamental domain of the principal adeles.

The theorem `isCovolumeOneAdeleHaar_adeleCovolumeHaar` proves that this is a covolume-one
additive Haar measure in the sense of `IsCovolumeOneAdeleHaar`. The domain has compact
closure, so its original mass is finite. Its translates by the countable subgroup of
principal adeles cover the adeles. Haar invariance and nonvanishing then imply that the
domain has positive mass. Scaling by the finite positive reciprocal preserves the Haar
property and gives this domain mass one.

This construction uses the relatively compact domain in `AdeleCovolumeDomain`.
