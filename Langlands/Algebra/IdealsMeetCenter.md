# Two-sided ideals that meet the center

`IdealsMeetCenter R` is the property of a ring `R` that every nonzero two-sided
ideal of `R` contains a nonzero central element. For a nontrivial ring in which
nonzero central elements are units, it gives simplicity. The module proves that the
property holds for matrix rings over commutative rings, passes to and from
products, is invariant under ring isomorphisms, and descends along a scalar
extension by a field. The module `Langlands.Algebra.ScalarExtensionFactors` uses
these facts to show that, for an algebra which becomes a product of matrix
algebras after scalar extension, the factors paired with matrix algebras of
positive size are simple. The proofs are elementary and are described below.

## Statements

- `IdealsMeetCenter.of_ringEquiv`: the property is invariant under ring
  isomorphisms. It pulls the ideal back, applies the property, and maps the
  central element forward.
- `IdealsMeetCenter.matrix`: for a commutative ring `S` and a finite type `n`,
  `Matrix n n S` has the property. If `r` lies in an ideal and `r a b ≠ 0`, then
  `∑ k, E_{k a} r E_{b k}` is the scalar matrix `r a b • 1`. It lies in the ideal, it
  is central (Mathlib's `Matrix.center_eq_range`), and it is nonzero.
- `IdealsMeetCenter.pi`: if every factor `R i` has the property, so does `∀ i, R i`.
  A nonzero `r` in an ideal `I` has a nonzero component `r i`. The elements `s` with
  `Pi.single i s ∈ I` form a two-sided ideal of `R i` which contains
  `r i` because `Pi.single i 1 * r = Pi.single i (r i)`. A nonzero central element
  `z` in it gives the nonzero central element `Pi.single i z` of `I`.
- `IdealsMeetCenter.pi_factor`: conversely, each factor of a product with the
  property has it. An ideal `J` of `R i` gives the ideal of the product made of the
  elements whose component `i` lies in `J` and whose other components vanish. The
  component `i` of a nonzero central element of that ideal is nonzero and central
  in `R i`.
- `functionalSlice φ`: for a field extension `E/F`, an `F`-algebra `A` and an
  `F`-linear functional `φ` on `E`, the `F`-linear map `E ⊗[F] A → A` with
  `t ⊗ a ↦ φ t • a`. Slices are compatible with multiplication by `t ⊗ b` up to
  replacing `φ` by `φ` composed with multiplication by `t`
  (`functionalSlice_mul_left`, `functionalSlice_mul_right`). Hence slices of central
  elements are central (`functionalSlice_mem_center`). A nonzero element has a
  nonzero slice, taken against a coordinate functional of a basis of `E`
  (`exists_functionalSlice_ne_zero`).
- `IdealsMeetCenter.of_scalarExtension`: if `E ⊗[F] A` has the property, so does
  `A`. For an ideal `I` of `A` and a nonzero `a ∈ I`, the elements of `E ⊗[F] A`
  all of whose slices lie in `I` form a two-sided ideal. It contains `1 ⊗ a`, which
  is nonzero because its slice against a functional with `φ 1 ≠ 0` is
  `φ 1 • a ≠ 0`. A nonzero central element of this ideal has a nonzero slice, and
  that slice is a nonzero central element of `I`. No finiteness of `E` over `F` or
  of `A` is assumed.
- `IdealsMeetCenter.isSimpleRing`: a nontrivial ring with the property, in which
  every nonzero central element is a unit, is a simple ring. A nonzero ideal
  contains a nonzero central element, which is a unit, so the ideal is the whole
  ring.
