# Elliptic split similitudes have a regular elliptic general linear component

Let `C` be a similitude model over a field `F` with split coordinates `P`, so that
`C.G ≅ GL_n(F) × Fˣ` (`P.groupEquiv`), the coefficient algebra `M = ∏_w B_w` being identified
with `F × F` by `P.ringEquiv`. An element of `C.G` is elliptic (`IsElliptic`) if no conjugate of
it lies in a proper standard Levi. This module shows that the general linear component of an
elliptic regular semisimple similitude is regular elliptic, that is, has irreducible
characteristic polynomial. This is the split case of the ellipticity used in the elliptic norm
criterion of Labesse, Astérisque 257 (1999), Proposition 2.5.3, p. 61.

## The idempotent of the split coordinates

`P.idempotent` corresponds to `(1, 0)`.

- `fst_eq_zero_iff`: the first split coordinate of `m` vanishes exactly when
  `m · P.idempotent = 0`.
- `idempotent_mul_self`, `conj_idempotent`: the idempotent is idempotent, and its coefficient
  conjugate is `1 - P.idempotent`, since the conjugation exchanges the two coordinates.
- `IsFirst w`: the idempotent is nonzero at the component `w`; then it equals `1` there
  (`idempotent_apply_eq_one`). `isFirst_bar_iff`: exactly one of `w` and its conjugate index is
  selected.
- `eq_zero_of_isFirst`, `fst_eq_zero_of_forall`: the first split coordinate of `m` vanishes
  exactly when `m` vanishes at every selected component.

## A standard Levi from a general linear block shape

- `reverse_reverse'`: reversing a block shape twice gives it back.
- `leviShape B`: the standard Levi shape with shape `B` at the selected components and the
  reversed shape at the others; this is compatible with the conjugation of indices.
- `entry_eq_zero_of_mem_leviSubgroup`: entries of a general linear Levi element between
  different blocks vanish (`mem_leviSubgroup_iff_offBlock_eq_zero`).
- `matrixUnit_entry`: by the similitude equation and `adjoint_entry`,
  `y_{w,i,j} = c_w((y⁻¹)_{w̄, j̄, ī}) · μ(y)` with `ī` the reversed index.
- `mem_standardLevi_leviShape`: a similitude whose general linear component lies in the Levi
  subgroup of `B` lies in the standard Levi of `leviShape B`. At the selected components the
  off-block entries vanish because their first split coordinates are the off-block entries of
  the general linear component. At the other components `matrixUnit_entry` expresses them by
  off-block entries of the inverse at the conjugate component, for the reversed shape
  (`val_coordinateBlock_reverse_rev`).
- `standardLevi_leviShape_ne_top`: when `B` has at least two blocks, this standard Levi is
  proper. The similitude with general linear component a transvection between the first two
  blocks and multiplier `1` does not lie in it.

## Ellipticity

`isRegularElliptic_fst`: if `γ` is regular semisimple and elliptic, its general linear
component is regular elliptic. Otherwise
`exists_twoBlock_of_regularSemisimple_of_not_regularElliptic` gives `g ∈ GL_n(F)` conjugating
that component into the Levi of a two-block shape `B`. The similitude `x` with general linear
component `g` and multiplier `1` then conjugates `γ` into the proper standard Levi
`leviShape B`, contradicting ellipticity.
