# Descent for the normalized unit group Grassmannian

`branchGrassmannian` proves `BranchGrassmannianStatement`, the geometric
field extension step for the normalized quotient in Ngô, *Le lemme
fondamental pour les algèbres de Lie* (2010), §3.6.2, p. 46.

Let \(L/k\) be an extension of algebraically closed fields. For a monic
\(P\in k[[t]][X]\) of positive degree, separable over \(k((t))\), write
\(D\) for the normalization of \(k[[t]][X]/(P)\) in its generic algebra.
The unit group scheme is defined using this same \(D\) over both fields.

`spectralNormalization` gives finite freeness over \(k[[t]]\) of rank
\(\deg P\), so a basis of the asserted size exists. To see that each
maximal ideal is principal, take its point in \(\operatorname{Spec}D\) and
the corresponding connected component. By `branchBasis`, this point is the
unique closed point on the component. Choose a representative of the
associated basis vector in the generic unit group. The generator
characterization of that vector supplies a generator of the ideal.

For any finite basis, `FiniteFreeAlgebraUnits.algebraPointsEquiv` and the
tensor symmetry identify affine points of the unit group scheme on \(S\)
with units in \(D\otimes_{k[[t]]} S\). Naturality follows from the affine
point comparison and the compatibility of tensor symmetry with maps in
each variable. This applies to both the coefficient extension on Laurent
series and the inclusion of power series into Laurent series over the
larger field.

Apply `branchExtension` in these coordinates. A loop over the larger field
is the product of a loop from the ground field and a positive loop over
the larger field. More precisely, for a loop \(x\) we get \(x=F(y)G(z)\),
where \(F\) extends the coefficients of a ground-field loop and \(G\)
restricts a positive loop to the punctured disc. The criterion
\(F(y)^{-1}x=G(z)\) proves equality of loop cosets.

Finally the unit group scheme is affine and smooth. Over the larger
algebraically closed field, `Loop.fieldCosetComparison` supplies a loop
coset representing each framed torsor. Descend this coset as above and
apply `Loop.ofCoset_natural` to recover the given torsor by base change.
