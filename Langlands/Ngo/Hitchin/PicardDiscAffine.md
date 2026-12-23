# The stack kernel on affine tests as the product of the local kernels

Source: B. C. Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS 111 (2010), Proposition 4.8.2(3) and §4.9.1 (pp. 68–70): the kernel of
`Bun_J ⟶ Bun_H` is the product over the points where `j` is not an isomorphism of
the local kernels, the factor at a point being given by restricting a `J`-torsor
with a trivialization of the induced `H`-torsor to the formal disc at that point.
This file states that description on the `Ω`-points with coefficients in an
`Ω`-algebra `A`, that is on the affine tests `Spec A`.

This file contains one definition and one statement; it does not prove the
statement.

## Setting

As in [PicardDiscReductionOfFiniteType](PicardDiscReductionOfFiniteType.md),
`X` is a scheme over a field
`k`, `t : Spec Ω ⟶ Spec k`, `X_Ω = family X (Over.mk t)` is the geometric curve and
`j : J ⟶ H` is a homomorphism of commutative group schemes over `X_Ω`. Here the
curve is regarded as a scheme over `Spec Ω` written
`Over.mk (X := Spec (.of Ω)) (projection X (Over.mk t))`, and the affine test
`Spec A` over `Spec Ω` is written `(algSpec (CommRingCat.of Ω)).obj (op A)`; this
is the object `discTest A` of `PicardDiscReduction` (which is defined as it). The
statement uses these literal forms because they are the ones of
`PicardKernelAffineExtensionStatement`, to which its conclusion is the input.

## Definition

`HasPicardDiscAffineReduction j` has the hypotheses of `HasPicardDiscReductionOfFiniteType j`
except that the group schemes `Q x` need not be affine or locally of finite type:
smooth affine `J` and `H`, an open `V` of `X_Ω` over which `j` is an isomorphism,
the finite set `S` of `Ω`-points `x` of `X` whose marks lie outside `V`, discs `d x`
centred at the points of `S`, the affineness and smoothness of the base changes of
`J` and `H` to the discs, and `KernelPresentation`s `P x` of the local kernels at
the discs by group schemes `Q x` over `Spec Ω`. It asserts maps `β A`, for the
`Ω`-algebras `A`, such that

- `β A` is a bijection from the classes of objects of the stack kernel over
  `Spec A` (the value of `picardKernel` on `Spec A`) to the `A`-points
  `Spec A ⟶ ∏ₓ Q x` of the product `GroupScheme.pi Q`;
- `β` is natural: for every morphism `g : Spec A' ⟶ Spec A` over `Spec Ω`, the
  point attached to the pullback of a class along `g` is the composite of `g` with
  the point attached to the class;
- `β` sends products to products: if `Q'` is a product of `R` and `S'` in the sense
  of `IsKernelProduct` (contracted product of the torsors, product of the
  trivializations), then the point of `Q'` is the product of the points of `R` and
  `S'` in the group `Spec A ⟶ ∏ₓ Q x`;
- for every object `F` of the stack kernel over `Spec A` and every `x ∈ S`, the
  `x`-component of the point of the class of `F`, sent by `P x` into the affine
  Grassmannian, is the local reduction of `F` at `d x` in the sense of
  `IsDiscReduction`.

## Statement

`PicardDiscAffineReductionStatement`: for a scheme `X` over a field `k` which is
smooth of relative dimension one and separated, an algebraically closed field `Ω`
with a point `t : Spec Ω ⟶ Spec k`, and every homomorphism `j : J ⟶ H` of
commutative group schemes over `X_Ω`, `HasPicardDiscAffineReduction j` holds.

## Relation to the product description

When the `Q x` are affine and locally of finite type over `Ω`, the maps `β A`, the
naturality and the compatibility with products are the hypotheses of
`PicardKernelAffineExtensionStatement` for the group `G = ∏ₓ Q x`, and
`PicardKernelThinStatement` supplies its thinness hypothesis. The representation
it produces has classifying point `β A` on each affine test, so the last clause
gives the identification of the factors required by `HasPicardDiscReductionOfFiniteType j`.
In this way `PicardDiscReductionOfFiniteTypeStatement` follows from
`PicardDiscAffineReductionStatement`, `PicardKernelThinStatement` and
`PicardKernelAffineExtensionStatement`; this file does not contain that
derivation.
