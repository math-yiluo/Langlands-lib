# The duality for one torus from the Galois description of the localization kernel

The module `Langlands.Stabilization.Elliptic.TorusShaAssembly` composes the steps of the duality
for a single torus.

`hasseGaloisEquiv` turns `NumberFieldHasseKernelGaloisStatement` into an equivalence between
`NumberFieldHasseKernel F G` and the Galois localization kernel `GaloisKernel G`, for a smooth
affine group $G$ over a number field $F$.

`torusCharEquiv`: assuming `NumberFieldHasseKernelGaloisStatement` and
`RealFundamentalClassStatement`, for a torus $T$ over $F$ split by a finite Galois subextension $K$
of $\bar F$, the everywhere locally trivial torsor classes of $T$ are in bijection with the complex
characters of `Coefficient.kerOne τ hτ`, where $\tau$ is the Galois representation on the geometric
cocharacters. It composes `hasseGaloisEquiv`, the inverse of
`TorusShaBridge.galoisKernelEquiv` and `TorusShaFinite.cokernelCharEquiv`, with the coordinates
`TorusShaLattice.latticeEquiv` on the cocharacters over $K$; the cocharacter representation is free
and finite over the integers by the Library's `latticeRepresentation_free` and
`latticeRepresentation_finite`, and a torus is affine and smooth
(`SplittingAssembly.isAffine_of_isTorus`, `IsTorus.smooth`).
