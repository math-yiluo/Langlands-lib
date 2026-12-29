# Weighted identities at fixed central character

This is the passage to projected geometric arguments for Arthur,
*A stable trace formula III. Proof of the main theorems*, §3, pp. 27–39,
(3.1), the principal case of (3.2), (3.8) and the principal case of
(3.9). The input `Realizes` records the source map, its singular pairing
before central projection and its compact correction.

`Realizes.ker_le` shows that the weighted functional on `arguments E`
annihilates the kernel of projection to `characterGeom E`. Indeed, every
element of the kernel vanishes on all almost compact classes by
`form_eq_zero`, so in particular on the value of the source map.
`Realizes.descend` is the induced linear map on the range, obtained by
factoring the weighted functional through the quotient by this kernel.
`descend_project` computes its value on every lift.

`character_value` identifies the result with the extension of the
projected distribution evaluated on the cuspidal class. Equality on any
full basis determines this class by linearity and separation, as proved
in `character_basis`. `character_correction` writes the result as the
original compact functional applied to the compact representative minus
the extension applied to the correction class.

For the ordinary map on the parabolic null space, `ordinary_lift`
expresses this pairing as the endoscopic integral minus the invariant
integral, evaluated on the same geometric lift. Each integral is the
sum over Levi heights of its value on the corresponding part of the
lift and the ambient slice of the input, by `projected_apply`.
`projected_sub` distributes subtraction over this sum using finite
support. Independence of the lift is proved for the difference.
`ordinary_character_correction` gives the compact term minus the
difference of the endoscopic and ordinary corrections.

For the principal map on the unstable parabolic null space,
`principal_lift` computes the pairing by the sum of stable integrals
over heights of any stable lift. `principal_character_correction`
subtracts the single stable correction. All identities apply to the
indicated projected spaces, including singular distributions.
