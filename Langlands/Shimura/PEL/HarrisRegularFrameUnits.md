# Units of scalar-extended regular frames

Algebraic lemmas about scalar extensions of the regular module of a
`ℚ`-algebra `D` with a positive involution.

- `scalarExtensionLinearEquiv` extends a `D`-linear isomorphism to a linear
  isomorphism over the scalar-extended algebra.
- `regularOperatorUnit`: a left-linear automorphism of the scalar-extended
  regular module is right multiplication by its value at one, which is a unit.
- `leftAdjoint_of_regularFrame`: if right multiplication by a unit carries a
  form to a multiple of a form with left adjoint `τ`, the first form has the
  same left adjoint (for an injective scalar extension).
- `frame_mul_eq_of_form`: if right multiplication by `g` carries the twist by
  `s` of the scalar-extended reference form to `c` times the reference form,
  then `g · s · σ(g) = c`.

These are the algebraic steps relating Weil-compatible Tate frames to frames
of a twisted reference form, that is, units `g` with `g · s · σ(g) = c`. Such
a unit is a similitude of the reference form only when `s` is scalar. In
general a similitude coordinate is obtained after a reference frame of the
same form is chosen (`AlgebraInvolution.RegularFormFrame.toSimilitude`). In
R. E. Kottwitz, *Points on Some Shimura Varieties Over Finite Fields*, J. AMS
5 (1992), §5, pp. 390–391, the level structures of PEL moduli problems are
orbits of module isomorphisms between the reference module and the adelic
Tate module that carry one form to a scalar multiple of the other. The
similitude group acts simply transitively on the right of the set of these
isomorphisms when it is nonempty, so a group coordinate needs a base point.
