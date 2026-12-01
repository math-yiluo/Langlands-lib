# Injectivity of the cross cup product for two abelian schemes

Let \(R\) be a local Artinian \(\mathbb Q\)-algebra and let \(A\), \(B\) be
abelian schemes over \(R\). Their product \(P=A\times_R B\) is the chosen fibre
product of the structure morphisms (`abelianProductIsPullback`). For finite
affine covers \(U\) of \(A\) and \(V\) of \(B\), let \(W\) be the product cover.
Let \(\kappa\colon H^1_{\mathrm{dR}}(A/R)_U\otimes_R H^1_{\mathrm{dR}}(B/R)_V
\to H^2_{\mathrm{dR}}(P/R)_W\) be the cross cup product `crossCupH1`,
\(x\otimes y\mapsto p_1^*x\cup p_2^*y\).

- `exists_abelianProductFrame`: the relative differentials of \(P\) have a
  finite global frame, since \(P\) is the product abelian scheme
  (`exists_finiteFreeRelativeDifferentials`).
- `productTensorH2Iso_negativeInversions_tmul` and
  `crossCupH1_eq_negativeInversions_and_injective`: suppose the covers carry
  involutive chart assignments for the two inversions. Then \(\kappa\) is the
  composite of the isomorphism `deRhamH1TensorIso_negativeInversions` onto
  the part of the degree-two cohomology of the tensor of the two total
  complexes on which both inversions act by \(-1\), the inclusion, and the
  product comparison `productTensorH2Iso`. In particular \(\kappa\) is
  injective. It suffices to compare on pure tensors
  (`deRhamH1TensorIso_negativeInversions_tmul`,
  `productTensorH2Iso_tensorDegreeOneCycles_crossCup`). The generic lemmas
  `moduleMap_apply_eq_of_eq` and `eq_and_injective_of_tmul_eq'` carry out the
  bookkeeping.
- `crossCupH1_injective_abelian`: \(\kappa\) is injective for arbitrary finite
  affine covers. The covers refine the doubled covers `inversionCover`, on
  which inversion acts by the involution `swapChart`. Refinement of
  \(\kappa\) is \(\kappa\) of the refined factors (`refinementH2_crossCupH1`).
  Degree-one refinement is bijective (`deRhamRefinement_bijective`), and
  degree-two refinement is injective by the frame (`refinementH2_bijective`).
- `crossCupH1_firstChern_unique`: for a line bundle \(\mathcal L\) on \(P\), at
  most one tensor \(t\) has \(\kappa(t)\) refining to the first Chern class of
  \(\mathcal L\) on some finite trivializing refinement of \(W\)
  (`RefinesToFirstChern.unique` and injectivity).
