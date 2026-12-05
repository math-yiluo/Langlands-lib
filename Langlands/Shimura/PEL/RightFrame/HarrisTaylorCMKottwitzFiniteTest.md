# The finite test function for the split-level Hecke action

Let \(G_f\) be the finite-adelic similitude group, and write \(g=(g_p,g^p)\)
under the splitting at a rational prime \(p\). Suppose the subgroup \(J\)
corresponds to \(L_p\times K^p\). The Hecke function of a rational local
element \(f\) extends to \(G_f\) by the rule
\[
g\longmapsto f(g_p)\mathbf 1_{K^p}(g^p).
\]
This is the function used by `KottwitzGlobal.splitLocalTest`. Its action uses
the counting normalization on the cosets \(gJ\), corresponding to Haar
measure with \(J\) of volume one.

`KottwitzUnramified.splitLocalHeckeElement` realizes this extension as an
element of the level Hecke algebra over a characteristic-zero coefficient
field. The proof identifies the cosets \(G_f/J\) with the product of the
local coset space and the coset space away from \(p\). It pushes the finite
support of \(f\) through the embedding at the identity coset of \(K^p\).
Invariance under \(J\) follows from the \(L_p\)-invariance of \(f\) and
invariance of membership in \(K^p\) under multiplication by its elements.

`splitLocalTest_eq_splitLocalHeckeElement` gives the pointwise equality
under a coefficient map into \(\mathbb C\).
`splitLocalHeckeAction_eq_heckeAct` reindexes the Hecke-action sum along the
coset embedding. The representative chosen for each resulting coset and
the image of its local representative act identically on \(J\)-fixed
vectors. `heckeAct_comp_splitLocalHeckeAction` then uses associativity of
the Hecke action to express the composition as a product.

`KottwitzGlobal.heckeConvolution_levelHecke` identifies the pointwise
convolution with evaluation of that same Hecke multiplication when the
second factor is the test of a Hecke element. It applies the coefficient
map to the coset-sum formula `LevelHecke.heckeMul_apply`.

These are consequences of the split local inclusion and action in
[HarrisTaylorCMKottwitzHeckeTraceReduction](HarrisTaylorCMKottwitzHeckeTraceReduction.md),
the finite test definitions in
[HarrisKottwitzGeometricSide](../HarrisKottwitzGeometricSide.md)
and the algebraic Hecke convolution in
[LevelHeckeAlgebra](../../LevelHeckeAlgebra.md).
