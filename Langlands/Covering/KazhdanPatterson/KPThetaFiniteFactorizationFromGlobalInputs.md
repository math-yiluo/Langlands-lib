# Finite exceptional factorization from global analytic inputs

`KPThetaFiniteFactorizationFromGlobalInputs` gives the finite restricted tensor product
assertion `KPThetaFiniteFactorizationStatement` from two global hypotheses.
`KPExceptionalGlobalKernelStatement` compares the Eisenstein residue with the normalized
long intertwining operator, and `KPEisensteinContinuationStatement` supplies meromorphic
continuation. [Kazhdan and Patterson, *Metaplectic forms*, §II.2, Theorem II.2.1, p. 118](https://www.numdam.org/item/PMIHES_1984__59__35_0/)

The proof applies `kpThetaFiniteComponentFromGlobalKernelAndContinuation` to obtain
isotypy at each finite place. It then applies `kpThetaFiniteFactorizationFromLocal` with
`kpThetaFiniteLocalTypeStatement`, which supplies irreducibility, scalar endomorphisms,
and the cofinite bound on the dimension of the level-fixed spaces of the local images.
The resulting assertion is isotypy of the residue span for the finite adelic cover,
with respect to the restricted tensor product of those images.
