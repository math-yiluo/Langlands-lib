# Proof that the Lie lattice of an integral model is in good position for a cocharacter

This module proves `Langlands.Endoscopy.Weighted.LeviLatticeActualStatement.{u}`
(module `Langlands.Endoscopy.Weighted.LeviLatticeActual`, see
[`LeviLatticeActual.md`](LeviLatticeActual.md)) for every universe `u`. The
entry theorem is `Langlands.Endoscopy.Weighted.leviLatticeActual`. The
statement is the decomposition $\mathfrak g=\mathfrak l\oplus\mathfrak u\oplus
\bar{\mathfrak u}$ and the good position of the lattice $\mathfrak k$ used by
Waldspurger, *À propos du lemme fondamental pondéré tordu* (2009), §4.4,
p. 146; the source and its reading are recorded on the statement page.

Throughout, $\lambda$ is the generic cocharacter `M.genericCocharacter χ` of
the cocharacter $\chi$ of the model. The proof reduces all three subspaces to
sums of adjoint weight spaces of $\lambda$ and the lattice to the image of the
weight decomposition of $\chi$ over $\mathcal O_F$. No characteristic
hypothesis is used.

## Weights of the opposite cocharacter

`powerHom_neg_one_comp` computes the composite of the power characters
$t\mapsto t^{-1}$ and $t\mapsto t^m$ of $\mathbb G_m$ as $t\mapsto t^{-m}$.
`weightSpace_opposite` proves, over any commutative ring, that the weight-$m$
space of the opposite cocharacter `Dynamic.oppositeCocharacter ν` is the
weight-$(-m)$ space of `ν`. Both inclusions are `weightSpace_le_comp` (module
`Langlands.GroupScheme.Rational.GenericLieWeights`) along $t\mapsto t^{-1}$,
using `Dynamic.oppositeCocharacter_oppositeCocharacter` for one of them.

## Weight decomposition over a ring

For a cocharacter `ν` of a relatively affine group scheme over a commutative
ring $k$, `positiveWeights ν` and `negativeWeights ν` are the sums of the
weight spaces of the weights $n\ge 1$ and $-n\le -1$. The finite family of
weight coefficients `DynamicRingLie.weightCoeffs` of the module
`Langlands.GroupScheme.Dynamic.RingLieProof` (when the group is locally of
finite type) has coefficients in the weight spaces of their exponents
(`weightCoeffs_mem`), sums to the vector (`weightCoeffs_sum`), recovers a
weight vector as its own coefficient of that weight
(`weightCoeffs_apply_of_mem`), and detects membership in a sum of weight
spaces by the vanishing of the other coefficients
(`mem_iSup_weightSpace_iff`). From these:

- `mem_sup`: every Lie vector lies in the weight-zero space plus the positive
  and negative parts (using `weightSpace_le_sup`);
- `disjoint_positive_negative` and `disjoint_zero_sup`: a vector in two of the
  three parts has all weight coefficients zero, hence is zero
  (`eq_zero_of_weightCoeffs`);
- `isCompl_zero_sup`: the weight-zero space is complementary to the sum of the
  positive and negative parts.

These are used over $F$ for $\lambda$ and over $\mathcal O_F$ for $\chi$.

## Integral weight vectors give generic weight vectors

`weightSpace_baseChange_mem` holds for an arbitrary ring map $k\to K$:
coefficient extension of a weight vector, followed by the inverse of the
base-change comparison `Lie.kernelBaseChangeLinearEquiv`, is a weight vector of
the base-changed homomorphism for the base-changed character.
`commBaseChangeIso_inv_comp_baseChange_powerHom` identifies the base change of
$t\mapsto t^n$, read through `Gm.commBaseChangeIso`, with $t\mapsto t^n$.
With `weightSpace_le_comp` and `lieKernelHomLinear_mem_weightSpace` along the
generic comparison `M.genericIso.hom`, `lieMap_mem_weightSpace` shows that the
Lie map of the model sends a weight-$n$ vector of $\chi$ to a weight-$n$ vector
of $\lambda$; `lieMap_mem_iSup` extends this to sums of weight spaces.

## The three subspaces of the Lie algebra

Over a field, `range_unipotentHom` and `range_centralizerHom` identify the
image of the Lie algebra of $U_G(\nu)$ with the positive part and that of
$Z_G(\nu)$ with the weight-zero space, by `SubgroupFunctor.lie_eq_range`, the
representability theorems `Dynamic.Affine.isRepresentedBy_unipotentHom` and
`Dynamic.Affine.isRepresentedBy_centralizerHom`, and the description
`dynamicLie` of their Lie algebras by weights. Hence:

- `range_cellLeviHom`: $\mathfrak l$ is the weight-zero space of $\lambda$
  (the Levi `M.cellLevi χ` is the centralizer scheme of $\lambda$);
- $\mathfrak u$ is `positiveWeights λ`;
- `range_unipotentHom_opposite`: $\bar{\mathfrak u}$ is `negativeWeights λ`, by
  `IntegralModel.genericCocharacter_opposite` and `weightSpace_opposite`.

## Assembly

- Injectivity: `Lie.targetMapLinear_injective`, the inclusion of the Levi
  being a monomorphism by `IntegralModel.isRepresentedBy_cellLeviHom`.
- `isCompl_ranges` and `disjoint_ranges`: `isCompl_zero_sup` and
  `disjoint_positive_negative` for $\lambda$ over $F$.
- `goodPosition`: an element $y$ of the lattice is the image of an integral
  Lie vector $X$; `mem_sup` for $\chi$ over $\mathcal O_F$ writes
  $X=a+b+c$ with $a$ of weight zero, $b$ positive and $c$ negative. The images
  of $a$, $b$, $c$ lie in the lattice by its definition and in $\mathfrak l$,
  $\mathfrak u$, $\bar{\mathfrak u}$ by `lieMap_mem_weightSpace` and
  `lieMap_mem_iSup`; additivity of the Lie map gives $y=a+b+c$.

Connected reductivity of $G$ enters only through its smoothness, which makes
$G$ locally of finite type; the hypothesis on the special fibre is not used.
`goodPosition` raises `maxHeartbeats` to 400000: the addition in the statement
comes from the field Lie algebra structure and the additivity lemmas produce
the addition of the underlying module, and matching the two unfolds long
instance paths.
