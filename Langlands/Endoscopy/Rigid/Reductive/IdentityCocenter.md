# The identity cocenter of a torus object

`TorusObject.IsValid.identityCocenter` gives the
[cocenter data](../ReductiveCocenter.md) for a valid torus object regarded
as a reductive object. It takes the same tori and the original quotient
map, with identity morphisms on the two groups. This choice realizes the
torus case of the reduction by cocenters in the study of Kaletha, *Rigid
inner forms of real and p-adic groups*, Theorem 4.11.

The source keeps the derived subgroup chosen in
[ReductiveLattice](../ReductiveLattice.md). For the target use the actual
trivial group, with its simply connected structure from
[CommutativeDerivedCoverConstruction](../../../GroupScheme/SimplyConnected/CommutativeDerivedCoverConstruction.md).
The source derived subgroup is also isomorphic to the trivial group by
commutativity and separatedness. The map of derived subgroups is that
isomorphism by uniqueness of morphisms to the trivial group. Both derived
subgroup functors are trivial, so the identity maps give the required fppf
quotients. The square is the identity law for composition.
