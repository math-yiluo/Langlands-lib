# Arithmetic normalization of stabilizer reciprocity

`LocalStabilizerStatement` concerns a finite Galois extension \(K/F\)
of nonarchimedean local fields in `Type`, with compatible valuations and
continuous inclusion, embedded in a specified separable closure \(\Omega\)
of \(F\) in any universe. The extension may be wildly ramified and the
characteristic may be two. All fields in the assertion lie in one tower.
The map \(q:W_F\to\operatorname{Gal}(K/F)\) is continuous and surjective.
It is the restriction of the projection to \(\operatorname{Gal}(\Omega/F)\).

For every intermediate field \(E\), let \(A_E\) be the inverse image of
its pointwise stabilizer. The statement gives a single function `art`
for all such groups. Values away from these groups are unrestricted.
`IsStabilizerAbelianization` says that on \(A_E\) the values are fixed
by the stabilizer, cover the fixed units, and come from a continuous
homomorphism with kernel the closure of the commutator subgroup.
`IsGeometricStabilizerFamily` specifies which homomorphism is meant.
For each \(w\in A_E\) its value is the image of a unit \(x\in E^\times\)
for which the projection of \(w\), taken over \(E\), is an arithmetic
Artin lift of \(x^{-1}\). As in `GeometricWeilReciprocityStatement`, the
geometric convention comes from the Library. The valuation and topology
on \(E\) are restricted from \(K\).

`IsIntermediateNorm` requires the determinant norm identity for **all**
intermediate fields \(B\subseteq E\), without a normality assumption on
\(E/B\). The value on \(A_B\) at \(w\in A_E\) is the image of \(N_{E/B}x\).
This conclusion is unconditional under the field hypotheses. The last
implication translates it into `IsStabilizerNorm` using the product over
left cosets in `TransversalNormStatement`, the first clause of
`ReductionNormsStatement`.

These are derived local class field theory inputs for the stabilizers
of Kaletha, *On L-embeddings and double covers of tori over local fields*,
§2 p. 1235 and Lemma 3.4.4 pp. 1244–1245. The norm compatibility is used
in §5.3, particularly the inflation of data in Corollary 5.3.4 p. 1265.
The statement does not assert the induced-torus character evaluation or
the quadratic transfer condition in `CoverDatum.IsArtinFamily`.
