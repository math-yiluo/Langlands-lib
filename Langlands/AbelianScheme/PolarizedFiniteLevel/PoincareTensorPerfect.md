# Perfectness and Hodge compatibility of the Poincaré tensor

Let \(R\) be an Artinian local \(\mathbb Q\)-algebra.

## The Hodge sequence

For an abelian scheme \(A\) with finite affine cover \(U\):

- `closedFormClass_exact`: the Hodge sequence
  \(\operatorname{closedForms}\to H^1\to\operatorname{structureH1}\) is exact.
- `exists_closedFormClass_retraction`: the closed-form classes are a direct
  summand, because the function term is free (`Function.Exact.splitSurjectiveEquiv`).
- `exists_hodge_decomposition`: a tensor \(t\) of degree-one classes of two
  abelian schemes with \((\pi_A\otimes\pi_B)(t)=0\) has the form
  \((\iota_A\otimes1)(u)+(1\otimes\iota_B)(v)\). This is right exactness of the
  tensor product (`TensorProduct.map_ker`).

## Square-zero quotients

Let \(I\) be an ideal with \(I^2=0\) and \(R/I\) local.

- `exists_closedFormClass_sub_mem_of_scalarPullbackH1`: if the reduction of a class
  \(z\) lies in the Hodge step of the quotient, then \(z\) differs from a
  closed-form class by an element of \(I\cdot H^1\). Closed forms lift
  (`quotientPullClosedForms_surjective`), and the kernel of reduction is
  \(I\cdot H^1\) through `deRhamH1QuotientEquiv`.
- `exists_closedFormClass_sub_deRhamPullbackH1_mem`: let \(a\) be an isogeny of
  reductions with corrected pullback \(L\). Every closed-form class of the source
  is \(L\) of a closed-form class of the target, modulo \(I\cdot H^1\). Apply the
  reduced Hodge compatibility of the rational inverse pullback
  (`deRhamRationalPullback_maps_reducedHodge` with `localIsogenyInverse`) and the
  previous item, then transport back by `deRhamPullbackIsoOfIsogeny`.
- `finrank_closedForms_eq_of_isogeny`: across such an isogeny, the closed forms
  of the target have the rank of the function cohomology of the source. The
  isogeny identifies the two de Rham modules, and each has twice the rank of
  either Hodge term (`finrank_H1_eq_two_mul_structureH1`,
  `finrank_closedForms_eq_finrank_structureH1`).

## The Poincaré tensor family

For a family of chosen duals and its Poincaré tensors `poincareTensorOf`, let
\(A\) have a reduction modulo \(I\) carrying a polarization \(\lambda\).

- `poincareTensorOf_functionBlock`: the block
  \(\beta\in\operatorname{structureH1}(A)\otimes\operatorname{closedForms}(A^\vee)\)
  satisfies \((\pi\otimes1)(t)=(1\otimes\iota)(\beta)\), and its contraction is
  bijective.
  - The function block of \(t\) vanishes
    (`toStructureH1_map_eq_zero_of_refinesToFirstChern`), so
    `exists_hodge_decomposition` applies.
  - The rank hypothesis of `tensorContraction_bijective_functionFormBlock` is
    `finrank_closedForms_eq_of_isogeny` for the transported polarization, which
    is an isogeny.
- `poincareTensorOf_perfect`: the family satisfies `Perfect`. Apply
  `tensorContraction_bijective_of_skew` with these inputs:
  - \(L\) is the corrected pullback by the transported polarization;
  - skewness is `poincareTensorOf_polarizationSwap`;
  - the ranks of the two de Rham modules agree through `deRhamPullbackIsoOfIsogeny`;
  - the retractions come from `exists_closedFormClass_retraction`;
  - the condition modulo \(\mathfrak m\) comes from
    `exists_closedFormClass_sub_deRhamPullbackH1_mem` and \(I\subseteq\mathfrak m\).
- `poincareTensorOf_hodgeCompatible`: the family satisfies `HodgeCompatible`, by
  `tensorContraction_mem_range_iff` from perfectness and the function block.
