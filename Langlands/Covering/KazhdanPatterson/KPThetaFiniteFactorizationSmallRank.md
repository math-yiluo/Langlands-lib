# Finite exceptional factorization in ranks zero and one

`KPThetaFiniteFactorizationSmallRank` asserts the finite restricted tensor product
factorization for the same covers, local factors, and reference vectors as
`KPThetaFiniteFactorizationStatement` when `Subsingleton (Fin r)` holds. This condition
means the rank is zero or one. [Kazhdan and Patterson, *Metaplectic forms*, §II.2, Theorem II.2.1, p. 118](https://www.numdam.org/item/PMIHES_1984__59__35_0/)

The rational Borel quotient and Weyl group are trivial in these ranks.
`kpEisensteinSmallRankContinuation` gives continuation using the determinant twist, and
`kpExceptionalGlobalKernelSmallRank` identifies the two normalized limits with the
inducing section. The local factorization and nonvanishing of the normalized long
intertwiner then give the corresponding properties of the Eisenstein residue.

The proof uses `kpThetaFiniteComponentProperties_of_residueInputs` to deduce isotypy
at each finite place, then `kpThetaFiniteFactorizationProperties_of_local` to assemble
the finite tensor product. `kpThetaFiniteLocalTypeStatement` supplies irreducibility,
scalar endomorphisms, and the cofinite fixed-line bound for the local images.
