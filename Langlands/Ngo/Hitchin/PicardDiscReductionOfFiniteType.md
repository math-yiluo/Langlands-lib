# Disc reductions with affine local kernels of finite type

Source: B. C. Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS 111 (2010), §§4.8.2 and 4.9.1 (pp. 68–70): the isomorphism between the kernel
of `Bun_J ⟶ Bun_H` and the product of the local kernels sends a `J`-torsor with a
trivialization of the induced `H`-torsor to its restrictions to the formal discs at
the points where `j` is not an isomorphism, framed on the punctured discs by the
trivialization.

## Setting

`X` is a scheme over a field `k`, `t : Spec Ω ⟶ Spec k`, and
`X_Ω = family X (Over.mk t)` is the geometric curve, viewed over `Spec Ω` as
`Over.mk (projection X (Over.mk t))`; `j : J ⟶ H` is a homomorphism of commutative group schemes over
`X_Ω`, and objects of the stack kernel over a test `T` (`picardKernelFiber`) are
`J`-torsors on `X_Ω ×_Ω T` with a `J`-equivariant map to `H`.

The [local reduction map](PicardDiscReduction.md) uses `discTest`,
`FormalDisc.familyMap`, `FormalDisc.groupComparison` and `IsDiscReduction`.
In the formulation here the local representatives are affine and locally
of finite type. The statement is unproved.

## Local presentations

`HasPicardDiscReductionOfFiniteType j` refines `HasPicardDiscProduct X t j` (from
`Langlands.Ngo.Hitchin.CameralPicardDefect`) by fixing the discs and the local
presentations. Under the hypotheses of `HasPicardDiscProduct` (smooth affine `J`
and `H`, an open `V` of `X_Ω` over which `j` is an isomorphism, and the finite
set `S` of `Ω`-points of `X` whose marks lie outside `V`), for discs `d x`
centred at the points `x ∈ S` and `KernelPresentation`s `P x` of the local
kernels by group schemes `Q x` over `Spec Ω` that are affine and locally of
finite type, it asserts a `PicardKernelRepresentation` `R` of the stack kernel
and an isomorphism `e : R.group ≅ ∏ₓ Q x` such that, for every `Ω`-algebra `A`,
every object `F` of the kernel over `Spec A` and every `x ∈ S`, the `x`-component
of the point of `R` given by `F` is sent by `P x` to the local reduction of `F`
at `d x`. The group of a `PicardKernelRepresentation` is affine and of finite
type over `Ω`, and the hypotheses on the `Q x` make the finite product
`∏ₓ Q x` affine and of finite type as well. The group schemes of
`IsPicardDiscKernel` satisfy them, since there `Q x` is affine and smooth.
The hypotheses that the base changes of `J`
and `H` to the discs are affine and smooth follow from those on `J` and `H`.
They appear so that the local Picard law and the map of affine Grassmannians in
the type of `P x` elaborate.

## Statement

For a scheme `X` over a field `k` which is smooth
of relative dimension one and separated, an algebraically closed field `Ω` with a
point `t : Spec Ω ⟶ Spec k`, and every homomorphism `j : J ⟶ H` of commutative
group schemes over `X_Ω`, `PicardDiscReductionOfFiniteTypeStatement` asserts
`HasPicardDiscReductionOfFiniteType j`. Choosing a disc and a
presentation at each point of `S` (which exist under the hypotheses of
`HasPicardDiscProduct`), it implies `HasPicardDiscProduct X t j`.
