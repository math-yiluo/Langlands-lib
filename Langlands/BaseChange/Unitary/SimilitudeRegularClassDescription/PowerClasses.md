# Power classes, fixed square classes and cyclic coboundaries

This module collects generic finiteness inputs for counting regular classes.

## Finite power classes

`PowerClassFinite m A` says that a commutative group `A` has finitely many `m`-th power classes
`A / A^m` and finitely many elements of order dividing `m`.

- `PowerClassFinite.of_mulEquiv`, `PowerClassFinite.pi`: the property transfers along group
  isomorphisms and to finite products.
- `PowerClassFinite.field`: it holds for `Kˣ`, `m ≠ 0`, when `K` is a characteristic-zero
  nonarchimedean local field. The power classes are finite by
  `finite_quotient_range_powMonoidHom`, and the `m`-th roots of unity are roots of
  `X^m - 1`.
- `PowerClassFinite.finiteAlgebra`: it holds for `Aˣ` when `A` is a finite reduced
  commutative algebra over such a field `F`. Such an `A` is Artinian and is the product of
  its residue fields (`IsArtinianRing.equivPi`). Each residue field is a finite extension of
  `F`, hence again a characteristic-zero nonarchimedean local field
  (`LocalField.FiniteExtension`).

## Square classes of fixed subgroups

`fixedFamily σ` is the subgroup fixed by a family of automorphisms `σ_j`.
`finite_fixedFamily_sqClasses` shows that if `PowerClassFinite 2 A` holds, then the fixed
subgroup of a finite family has finitely many square classes. For a fixed element `a`, choose
a fixed representative `r` of its square class in `A` and a root `s` with `s² = r⁻¹ a`. Then
each `σ_j(s) s⁻¹` is a square root of one. The code of `a` is its class in `A / A²` together
with these finitely many roots of one. If `a` and `b` have equal codes, they share `r`, and
the quotient `s⁻¹ t` of their roots is fixed with square `a⁻¹ b`. So `a` and `b` have the
same square class in the fixed subgroup.

## Cyclic coboundaries

Let `θ` be an automorphism of a commutative group `T`. The cyclic norm is
`cyclicNormHom θ d (x) = ∏_{i<d} θ^i(x)`, and the coboundary is
`coboundaryHom θ (u) = θ(u) u⁻¹`.

- `pow_mul_inv_cyclicNorm_mem`: for every `x`, the element `x^d N(x)⁻¹` is a coboundary. The
  proof is by induction on `d`, using `apply_cyclicNormHom_mul`.
- `exists_cyclicCode`: the elements of cyclic norm one carry a code with values in
  `T / T^d × {ζ | ζ^d = 1}`. Elements with equal codes differ by a coboundary. The code
  records the class of `r` modulo `d`-th powers and the norm of a `d`-th root of `r`
  relative to a fixed representative of that class. If two codes agree, then `r' = r x^d`
  with `N(x) = 1`, so `x^d` is a coboundary.

The square-class and power-class finiteness of local fields is classical (Serre, *Corps
locaux*, Chapitre XIV). Here it enters as the finiteness of the classes in Labesse,
Astérisque 257 (1999), §2.5.
