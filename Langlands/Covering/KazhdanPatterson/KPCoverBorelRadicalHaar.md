# Covolume-one measure on the standard Borel radical

Over a number field \(K\), `kpStandardBorelEntryHaar` pulls the product of
copies of an additive measure in the strict upper coordinates back to the
adelic points of the standard Borel radical. The map used for the pullback is
the inverse of `kpStandardBorelRadicalMatrixHomeomorph`.

Suppose the additive measure is Haar and gives the principal adele lattice
covolume one. In matrix coordinates the pullback measure is finite on
compacts and left invariant. The rational lattice matches the embedded
rational pattern subgroup. Its standard measurable transversal has volume
one, since it is a product of scalar transversals, each of volume one.
Pulling back the transversal gives the Haar characterization of the
normalized measure on the scheme radical.

Consequently `measurePreserving_kpStandardBorelRadicalMatrixHomeomorph`
identifies the unipotent Haar measure normalized as in Bernstein–Lapid,
*On the meromorphic continuation of Eisenstein series*, §2.2, with the
full upper entry measure built from the scalar measure in the
Kazhdan–Patterson Borel formulas of *Metaplectic Forms*, II.1.
