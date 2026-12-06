# Compact support of the finite test in Kottwitz's geometric trace comparison

The finite test in Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), §§4–5, uses a finite Hecke element
convolved with the product of a spherical function at \(p\) and a level indicator
away from \(p\). The module `HarrisKottwitzGeometricSide` writes this function as
`heckeConvolution ι h (splitLocalTest σ p Kaway f)`. Compact support of this
function follows from compactness of the level and the finite support of the
Hecke elements on the respective coset spaces.

`splitLocalTestTranslators` lifts a chosen representative of each coset in the
support of \(f\) to the finite adelic group with identity coordinate away from
\(p\). The theorem `hasCompactSupport_splitLocalTest` uses this finite set to
bound the support. If the product test is nonzero at \(x\), then the local
coordinate determines one of those
cosets and the away coordinate belongs to \(K^{p}\). Multiplying \(x\) on the
left by the inverse of that lift puts its two coordinates in \(L_p\) and
\(K^{p}\), respectively. The product-level hypothesis then puts the resulting
element in the compact level. The finite union of these translates is compact.

`hasCompactSupport_heckeConvolution` applies the same argument to the finitely
supported sum defining convolution. A nonzero sum requires an evaluation of
the input function at a point in its topological support. Each summand uses
one left translate, so the support of the convolution is contained in a finite
union of translates of the compact topological support of the input.
