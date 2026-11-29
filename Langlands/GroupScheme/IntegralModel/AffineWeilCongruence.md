# Congruence kernels of restrictions of integral models

Module `Langlands.GroupScheme.IntegralModel.AffineWeilCongruence`. All declarations are at an
arbitrary universe `u`.

## Statements

Let `A → B` be a finite projective ring map and `G` a group scheme over `Spec B` that is
affine and locally of finite type, with Weil restriction `R_{B/A} G`
(`AffineWeil.groupScheme A B G`).

- `AffineWeil.affinePointMap_ofId_sectionsCoeffEquiv_eq_one_iff A B G I x` (namespace
  `Langlands.GroupScheme`): for an ideal `I` of `A` and a section `x` of `R_{B/A} G` over
  `Spec A`, the image of `x` in `(R_{B/A} G)(A / I)` is the identity if and only if the
  corresponding section of `G` over `Spec B` (`AffineWeil.sectionsEquiv A B G x`) has identity
  image in `G(B / I B)`, where `I B` is `I.map (algebraMap A B)`. Points are taken in the
  coefficient form `AffineWeil.sectionsCoeffEquiv` and moved along `Algebra.ofId`.
- `IntegralModel.AffineWeilGeneric.mem_congruenceKernelAt_iff A F O K M n x`: let `A` be a
  local domain with fraction field `F`, `O` a domain with fraction field `K` that is a finite
  projective `A`-algebra (compatibly with `F → K`), and `M` a smooth integral model over `O` of
  an affine group `G` over `K` that is locally of finite type. For an integral section `x` of
  the restricted model `AffineWeilGeneric.model A F O K M`, `x` lies in the `n`-th congruence
  kernel (`IntegralModel.congruenceKernelAt n`, the kernel of reduction modulo `𝔪_A^n`) if and
  only if the corresponding integral section of `M` (`AffineWeilGeneric.modelSectionsEquiv`)
  has identity image in `M(O / 𝔪_A^n O)`.

## Mathematical origin

This is the functor of points of the Weil restriction, `(R_{B/A} G)(S) = G(B ⊗_A S)` for
`A`-algebras `S`, evaluated at `S = A / I`, together with `B ⊗_A A / I ≅ B / I B`. It is a
standard fact and is not taken from a specific source.

## Proof

1. The Library's point bijection `AffineWeil.pointsEquiv` of the restriction is natural in the
   `A`-algebra (`AffineWeil.pointsEquiv_naturality`), and on `A` itself it is the composition of
   `AffineWeil.sectionsEquiv` with the identification `AffineWeil.tensorUnitPointsEquiv` along
   `B ⊗_A A ≅ B` (`Algebra.TensorProduct.rid`).
2. So the image of `x` in `(R_{B/A} G)(A / I)` corresponds to the image of the section of `G`
   along `B → B ⊗_A A / I`. Composing with the isomorphism
   `Algebra.TensorProduct.quotIdealMapEquivTensorQuot` from Mathlib turns this into
   `B → B / I B`; two `B`-algebra maps out of `B` agree, so the map is `Algebra.ofId`. Since
   `G` applied to an isomorphism of coefficients is a group isomorphism, triviality is
   unchanged (the private lemma `affinePointMap_eq_one_iff_of_comp`).
3. For the generic restricted model, the reduction map modulo `𝔪_A^n` is the base change of
   sections along `Spec (A / 𝔪_A^n) → Spec A`, which in coefficient form is moving the point
   along `Algebra.ofId` (`AffineWeil.sectionsCoeffEquiv_baseChangeSectionHom`). The first
   statement with `I = 𝔪_A^n` concludes.
