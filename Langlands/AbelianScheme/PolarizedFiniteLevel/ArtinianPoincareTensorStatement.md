# The filtered Poincaré tensor on degree-one de Rham cohomology

`ArtinianPoincareTensorFamily` supplies the degree-one by degree-one tensor of the
Poincaré class for abelian schemes and chosen affine covers of their duals.
Its contraction identifies the dual of the first module with the second module
(`Perfect`). Under this identification, functionals annihilating the first
Hodge step correspond to the Hodge step on the dual abelian scheme
(`HodgeCompatible`). `QuotientPerfect` and `QuotientHodgeCompatible` are the
same conditions for the scalar extension of the tensor to the quotient
\(R/I\). These four conditions are required for abelian schemes whose
reduction modulo \(I\) carries a polarization, given by a dual witness of the
reduction and a dual-valued homomorphism satisfying `DualWitness.IsPolarization`.

The remaining equations encode interchange after pullback by a polarization,
contravariant functoriality for a rational endomorphism and its dual, and
simultaneous transport of a scheme and its dual by an isomorphism on the
reduction. They use the corrected cohomology pullbacks and the actual dual
base-change comparisons. `ArtinianPoincareTensorStatement` asserts existence
of data satisfying these equations. It is the tensor formulation of the
filtered comparison used by Lan, *Arithmetic compactifications of PEL-type
Shimura varieties*, 14 March 2021 revision, printed pp. 156–157.
