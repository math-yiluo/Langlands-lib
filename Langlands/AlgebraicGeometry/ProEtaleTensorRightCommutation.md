# Tensoring on the right: commutation with extension by zero and pullback

The module `Langlands.AlgebraicGeometry.ProEtaleTensorRightCommutation` gives isomorphisms of
functors of the form `τ ⋙ F ≅ F ⋙ τ'`, where `τ` and `τ'` tensor on the right with a fixed
complex. Such an isomorphism says that `F` commutes with the two twists, naturally in the
argument of `F`. The functors `F` are derived extensions by zero along open immersions and
derived pullbacks, on the derived categories of module objects over the pro-étale coefficient
ring `condensedRingObj Λ X` of weil-conjectures, for a commutative ring object `Λ` of condensed
abelian groups. Two generic constructions, pasting and a braiding, let one move a twist through
a composite of such functors.

Notation: for an open immersion `j`, `D(j_!)` is the levelwise extension by zero
`D((j)_!open⟦Λ⟧)`. For a morphism `g`, `Lg^*` is the derived pullback `L((g)^*⟦Λ⟧)`. `⊗` is the
derived tensor product, and `tensorRight N` is the functor `M ↦ M ⊗ N`.

## Definitions

All are in the namespace `Langlands.ProEtale`.

| Declaration | Isomorphism of functors | Hypotheses |
| --- | --- | --- |
| `commIsoComp n m` | `τ₁ ⋙ F ⋙ G ≅ (F ⋙ G) ⋙ τ₃` | `n : τ₁ ⋙ F ≅ F ⋙ τ₂`, `m : τ₂ ⋙ G ≅ G ⋙ τ₃`, any categories |
| `tensorRightCompIsoOfIso e F` | `tensorRight X ⋙ F ≅ tensorRight Y ⋙ F` | `e : X ≅ Y` in a monoidal category |
| `tensorRightBraidingIso X Y` | `tensorRight X ⋙ tensorRight Y ≅ tensorRight Y ⋙ tensorRight X` | a braided monoidal category |
| `openImmersionProjectionNatIso Λ j N` | `tensorRight (Lj^* N) ⋙ D(j_!) ≅ D(j_!) ⋙ tensorRight N` | `j : U → X` an open immersion |
| `openImmersionProjectionNatIsoOfIso Λ j e` | `tensorRight M' ⋙ D(j_!) ≅ D(j_!) ⋙ tensorRight N` | `j` an open immersion, `e : Lj^* N ≅ M'` |
| `leftDerivedUpperStarTensorRightIso Λ g e` | `tensorRight N ⋙ Lg^* ≅ Lg^* ⋙ tensorRight N'` | `g : Y → X` any morphism, `e : Lg^* N ≅ N'` |

On objects these are, in order: `G(F(τ₁ M)) ≅ τ₃(G(F M))`; `F(M ⊗ X) ≅ F(M ⊗ Y)`;
`(M ⊗ X) ⊗ Y ≅ (M ⊗ Y) ⊗ X`; the projection formula `D(j_!)(M ⊗ Lj^* N) ≅ D(j_!) M ⊗ N`;
`D(j_!)(M ⊗ M') ≅ D(j_!) M ⊗ N`; and `Lg^*(M ⊗ N) ≅ Lg^* M ⊗ N'`.

## Constructions

- `commIsoComp` whiskers `n` on the right by `G` and `m` on the left by `F` and composes them
  with associators of functors.
- `tensorRightCompIsoOfIso` whiskers `tensoringRight` applied to `e` by `F`.
- `tensorRightBraidingIso` composes the inverse of `tensorRightTensor X Y`
  (`M ⊗ (X ⊗ Y) ≅ (M ⊗ X) ⊗ Y`), `tensoringRight` applied to the braiding `β_ X Y`, and
  `tensorRightTensor Y X`. On the derived categories of module objects a braiding is
  `DerivedCategory.braidedCategory'` of weil-conjectures (module
  `WeilConjectures.CategoryTheory.Monoidal.Instances.DerivedCategoryBraided`), which is not an
  instance and is supplied as a local instance where it is used.
- `openImmersionProjectionNatIso` has the components `openImmersionProjectionIso Λ j M N` of
  `Langlands.AlgebraicGeometry.ProEtaleZeroExtensionProjection`, the projection map
  `ProEtale.CondensedRing.openImmersionProjectionComparison'` of weil-conjectures made an
  isomorphism by the derived projection formula for the extension by zero. Naturality in `M`
  is the naturality of that projection map in its first variable.
- `openImmersionProjectionNatIsoOfIso` precomposes it with `tensorRightCompIsoOfIso` applied
  to `e.symm`.
- `leftDerivedUpperStarTensorRightIso` is the inverse of `Functor.Monoidal.commTensorRight`
  for the monoidal structure of the derived pullback
  (`ProEtale.CondensedRing.monoidal_leftDerivedUpperStar` in weil-conjectures), followed by
  `Lg^*` whiskered with `tensoringRight` applied to `e`.

## Use

A functor built as a composite of extensions by zero, pullbacks and tensor products with fixed
complexes commutes with twisting by a complex pulled back from a common base. One proves this by
pasting one square per step with `commIsoComp`: the projection formula for the extension by
zero steps, the monoidal structure for the pullback steps, and the braiding for the tensor
steps. `Langlands.Correspondence.Laumon.LocalFourierKernelBaseLineProof` applies this to the
local Fourier kernels.
