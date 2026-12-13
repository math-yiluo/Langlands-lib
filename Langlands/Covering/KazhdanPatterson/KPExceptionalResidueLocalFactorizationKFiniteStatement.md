# Local factorization of the exceptional residue on compact-finite sections

This variant of `KPExceptionalResidueLocalFactorizationStatement` uses the submodule
`kpArchimedeanFiniteEisensteinSections` of `KPCoverBorelAutomorphy` throughout.
Write \(F\) for this intersection of smooth finite-level Eisenstein sections with the vectors
whose right translates by the preimage of the standard archimedean compact subgroup span
a finite-dimensional complex space. The ambient function types are unchanged.

`KPExceptionalResidueLocalFactorizationKFiniteProperties` uses the supplied rational lift. It takes the same
exceptional character, real exponent, root Hecke characters and completed L-functions as
`KPExceptionalResidueLocalFactorizationProperties`. The dominant chamber identity for flat families,
meromorphy on the common set \(U\) and the normalized limit `IsKPExceptionalResidue` for
\(\theta\) are all required only for inputs in \(F\). The assertion is conditional on such
continuation and residue data. `KPExceptionalResidueLocalFactorizationKFiniteStatement` specializes this property
to the Hilbert-symbol cover with its rational lift under the inverse-symbol defect and
torus injectivity hypotheses, for every injective coefficient character.

Keep the local data of `KPThetaFiniteComponentProperties` at a finite place \(v\), including
the guarded equality of central characters, the lift of the longest permutation, the Haar
measure and the intertwiner \(I\) satisfying `HasKPIntertwiningIntegral`.
Consider complex linear maps \(T\) from the local principal series of \(P\) into functions
on the adelic cover. Their values must lie in \(F\), they must intertwine the local action
with right translation through `WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding`, and they
must satisfy \(Ix=0\Rightarrow\theta(Tx)=0\). The assertion is that \(F\) lies in the sum
of the ranges of these maps. The vanishing condition selects the maps in the sum.

This formulation isolates the local step in the argument of Kazhdan and Patterson,
*Metaplectic forms*, pp. 114 and 118. In the tensor picture, holding the other factors
fixed should give maps through which the residue depends only on the image under the
local long integral. The statement only asks for the spanning and kernel properties.
It specifies no normalization scalar and assumes no factorization of a general section
as a single tensor.
