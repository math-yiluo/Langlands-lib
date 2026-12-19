# Lie kernel coordinates of a corepresented group with a polynomial coordinate algebra

All rings use one universe `u`. Let `R` be a commutative ring, `F` a group functor on
commutative `R`-algebras corepresented by `B` through `e`, and `G = groupScheme F e` the
corresponding affine group `Spec B` over `Spec R`. For an `R`-algebra `A`, the Library's
Lie kernel `lieKernel G A` is the kernel of reduction `G(A[ε]) → G(A)` on dual numbers;
when `G` is affine over the base, `Additive (lieKernel G A)` is an `A`-module
(`lieKernelModule`). This module computes that module in coordinates when `B` is a
polynomial algebra.

## Polynomial points

`polynomialPointEquiv hy S` is stated for any commutative `R`-algebra `A` and
`y : Fin n → A` with `MvPolynomial.aeval y` bijective: algebra maps `A →ₐ[R] S` correspond
to their values on `y`, `f ↦ f ∘ y`, with values in `Fin n → S`
(`polynomialPointEquiv_apply`). The inverse is `aeval v` composed with the inverse of the
algebra isomorphism `MvPolynomial (Fin n) R ≃ A`.

## Coordinates of Lie kernel points

Let `A` be a commutative `R`-algebra.

- `lieKernelPoint e A X` is the point of `F` over `A[ε]` corresponding to `X` in the Lie
  kernel, through `affinePointsEquiv`. `map_fstHom_lieKernelPoint`: it reduces to the
  identity along `A[ε] → A`.
- `fst_coord_lieKernelPoint`: the constant parts of its coordinates are those of the
  identity, `(coord e (lieKernelPoint e A X) b).fst = coord e 1 b`.
- `lieKernelCoord e A X b` is the infinitesimal part `(coord e (lieKernelPoint e A X) b).snd`.
  It is additive in `X` (`lieKernelCoord_add`, from the Library's `snd_coord_mul`) and
  `A`-linear (`lieKernelCoord_smul`, from the action of the scaling `ε ↦ cε`).
- `lieKernelCoord_map`: if `G` is affine over the base, then for an `R`-algebra map
  `f : A →ₐ[R] A'` the coordinates of the image of `X` under change of coefficients
  (`lieKernelMapLinear G f`) are the images `f (lieKernelCoord e A X b)`.

## The coordinate isomorphism

Assume `G` is affine over the base and `y : Fin n → B` with `MvPolynomial.aeval y`
bijective.

- `lieKernelCoordLinear e A y` is the `A`-linear map `X ↦ (j ↦ lieKernelCoord e A X (y j))`.
- `lieKernelCoordLinear_injective`: two Lie kernel points with the same infinitesimal
  `y`-coordinates have the same constant parts (those of the identity), hence the same
  values on `y`, hence the same classifying algebra map `B → A[ε]`
  (`polynomialPointEquiv`), hence they are equal.
- `lieKernelCoordLinear_surjective`: given `v : Fin n → A`, the algebra map
  `B → A[ε]` sending `y j` to `coord e 1 (y j) + v j ε` (by `polynomialPointEquiv`) defines
  a point over `A[ε]` that reduces to the identity, because its values on `y` reduce to
  those of the identity; its infinitesimal coordinates are `v`.
- `lieKernelCoordEquiv e A hy : Additive (lieKernel G A) ≃ₗ[A] (Fin n → A)` is the resulting
  linear equivalence, with `lieKernelCoordEquiv_apply` (the `j`-th coordinate is
  `lieKernelCoord e A X (y j)`) and `lieKernelCoordEquiv_map` (change of coefficients acts
  coordinatewise).

So the Lie algebra of an affine group whose coordinate ring is a polynomial algebra on `y`
is free on the differentials of the `y j`, over every coefficient algebra.

## Provenance

This is the standard identification of the tangent space at the identity with the dual
of `I/I²` for an affine group whose coordinate ring is polynomial. The statements and
proofs are internal to the Library and do not follow a specific published source.
