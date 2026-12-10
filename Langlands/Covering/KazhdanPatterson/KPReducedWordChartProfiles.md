# Weighted chart profiles along a reduced word

`KPReducedWordChartProfiles` gives a finite family of entire rank-one Mellin
parameters labeled by archimedean places, with repetition allowed. It gives
a single continuous lifted chart on the product domain. Its archimedean
matrix projection is smooth and its finite-adelic projection is the identity.
The finite anchors and scalar coefficients depend on the base evaluation
point. The coefficients may also depend on the spectral parameter.

`exists_kpReducedWordChartProfiles` assumes the idelic power-coroot
homomorphisms and a covolume-one adelic Haar measure that splits as a positive
multiple of archimedean Lebesgue measure times a nonzero, σ-finite
finite-adelic measure. It assumes a right level that projects into the
standard compact and contains all sufficiently small cover elements whose
archimedean projection is the identity. The same profiles work for the flat
families of all sections of the given character fixed by that level. On the
intersection of the Eisenstein convergence set and a sufficiently regular
positive chamber, the unnormalized intertwining integral of the flat family
at a purely archimedean left translate of the base point is a finite sum of
weighted chart integrals. The height-normalized intertwiner lies in the
Weyl-conjugate section space and is fixed by the same level.

The proof uses induction on the inversion count. An adjacent descent of the
inverse permutation supplies a length-additive factorization and puts the
outer simple root in positive order after the inner Weyl action. The bounds
for consecutive parameter differences imply the bound for this ordered pair.
The adelic length-additive composition step uses
`borelIntertwiningIntegral_mul_of_add`. The Eisenstein convergence hypothesis
supplies integrability of the product-permutation integrand at each
evaluation point. In Kazhdan and Patterson, *Metaplectic Forms*,
Proposition I.2.3(a), pp. 62–63, gives the local antecedent with absolute
convergence of the two consecutive local integrals, and Proposition II.1.2,
p. 110, gives the adelic integrals. Restoring the height of the normalized
inner section gives the inner unnormalized integral. The induction adds
one block of archimedean places for each simple reflection. Fubini's theorem
joins the inner and outer chart blocks and the finite coefficients multiply.
The identity permutation uses the empty chart product.
