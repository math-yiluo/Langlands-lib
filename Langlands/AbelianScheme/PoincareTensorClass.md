# Doubly odd classes on the product cover come from tensors of first classes

Keep the setting of `PoincareProductOddness`: \(A\) is an abelian scheme over
\(\operatorname{Spec}R\) for a local ring \(R\), \(A^\vee\) is the dual abelian
scheme of `dualAbelianSchemeFromEvaluation`, \(U\) and \(V\) are finite affine
open covers of \(A\) and \(A^\vee\) with chart assignments \(\alpha\), \(\beta\)
for the two inversions, and \(W\) is the product cover of
\(P=A\times_R A^\vee\). Write
\(\psi\colon H^2(\operatorname{Tot}C(U)\otimes\operatorname{Tot}C(V))\cong
H^2_{\mathrm{dR}}(P/R)_W\) for the degree-two product isomorphism
`productTensorH2Iso`. Here \(C(U)\) and \(C(V)\) are the exterior Čech–de Rham
bicomplexes, \(\operatorname{Tot}\) is the total complex, and the
Alexander–Whitney input is `alexanderWhitneyLowDegreeQuasiIso`.

## Transport of oddness

`homologyMap_firstPullback_productTensorH2Iso_inv` concerns a degree-two class
\(c\) on \(W\) that is negated by pullback along the inversion of the first
factor, with chart assignment \(\alpha\times\mathrm{id}\). For such \(c\), the
tensor of the two factor pullbacks (inversion on \(A\), identity on
\(A^\vee\)) negates \(\psi^{-1}c\).
`homologyMap_secondPullback_productTensorH2Iso_inv` is the analogue for the
inversion of the dual factor. Both statements instantiate the naturality
`productTensorH2Iso_pullback` of \(\psi\) for the two product morphisms. The
small module lemma `eq_neg_inv_of_hom_eq_neg` then concludes: if an
isomorphism \(I\) sends \(y\) to \(-c\), then \(y=-I^{-1}c\).

`tensorOfTotalsMap_firstInversion` and `tensorOfTotalsMap_secondInversion`
identify these tensor maps with the first- and second-factor endomorphisms
`tensorFirstEnd` and `tensorSecondEnd`, applied to the inversions
`deRhamInversion` of the two total complexes. The proof uses that the pullback
along the identity with the identity chart assignment is the identity
(`exteriorCechBicomplexPullback_eq_id`). It also uses the generic statements
`tensorOfTotalsMap_id_right` and `tensorOfTotalsMap_id_left`: a bicomplex map
tensored with the identity is the corresponding factor endomorphism of the
tensor of the totals.

`productTensorH2Iso_inv_mem_involutionPart` combines these. Suppose \(c\) is
negated by both inversions. Then \(\psi^{-1}c\) lies in
`tensorHomologyInvolutionPart` for the scalar \(-1\), the part of degree-two
tensor cohomology on which both factor inversions act by \(-1\).
`mem_involutionPart_neg_of_homologyMap` is the elementwise reformulation it
uses.

## The tensor

Assume in addition that \(R\) is Artinian and a \(\mathbb Q\)-algebra, and that
\(\alpha\), \(\beta\) are involutions.
`deRhamH1TensorIso_negativeInversions` identifies
\(H^1_{\mathrm{dR}}(A/R)_U\otimes_R H^1_{\mathrm{dR}}(A^\vee/R)_V\) with that
negative part. `exists_tensor_productTensorH2Iso` therefore gives, for every
degree-two class \(c\) on \(W\) negated by both inversions, a tensor \(t\)
whose image under this isomorphism, followed by the inclusion and \(\psi\), is
\(c\). The generic step is `exists_iso_submodule_preimage`.

By `exists_odd_poincareFirstChernClass`, the class on \(W\) refining to the
first Chern class of the Poincaré bundle satisfies these hypotheses.

## The cross cup product

Let \(\kappa\colon H^1_{\mathrm{dR}}(A/R)_U\otimes_R
H^1_{\mathrm{dR}}(A^\vee/R)_V\to H^2_{\mathrm{dR}}(P/R)_W\) be `crossCupH1`,
the map \(x\otimes y\mapsto p_1^*x\cup p_2^*y\). For an arbitrary pair of
abelian schemes, `crossCupH1_eq_negativeInversions_and_injective`
(`CrossCupInjective`) identifies \(\kappa\) with the negative-part
isomorphism followed by the inclusion and \(\psi\), and shows that
\(\kappa\) is injective. `exists_crossCupH1_eq` applies this with the second
abelian scheme the dual: every degree-two class on \(W\) negated by both
inversions lies in the image of \(\kappa\).

`exists_crossCupH1_poincareFirstChernClass` applies this to the class of
`exists_odd_poincareFirstChernClass`. The result is a tensor \(t\), a finite
affine refinement \(V'\) of \(W\) with refinement map \(\rho\), and frames
\(e\) of the Poincaré bundle on \(V'\), such that the refinement of
\(\kappa(t)\) to \(V'\) is the first Chern class of the Poincaré bundle
computed with \(e\).
