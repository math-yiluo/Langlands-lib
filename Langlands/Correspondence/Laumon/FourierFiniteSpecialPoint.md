# The geometric special point of a finite Fourier target

The first vertex in the specialization sequence of Laumon (1987),
(2.3.2), pp. 159–160, comes from restriction to the geometric special
point of the target trait. `FiniteFourierTargetTraitResidueStatement`
identifies the restriction of the trait map to its residue field for
any extension of fields `κ/k` and coordinate `a ∈ κ`. It is the
`κ`-valued point of the affine target with coordinate `a`.

The trait map evaluates the target coordinate at `a + t`. Its residue
map is the constant coefficient, so it fixes the constants and sends
the uniformizer to zero. `finiteFourierTargetTrait_residue` checks the
resulting polynomial ring map on the coefficients and the variable.
The composite from the geometric special point of the strict identity
chart therefore factors through this `κ`-valued point.
`finiteFourierTargetSpecialPoint_base` identifies its image with
`fourierBaseChangePoint k κ a`.

For finite `k` and `κ` and a prime `ℓ` different from `char k`,
`geometricStalkDimension_finiteFourierTargetSpecialPoint` compares the
geometric stalk dimension of each adic cohomology sheaf of a bounded
constructible complex with `stalkDimension` at the corresponding closed
point. It identifies the strict residue field with an algebraic closure
of `k` by passing through the field of constants of the strict trait.
The resulting reparametrized point factors through the geometric fibre
over `k`. `stalkDimension_eq_geometricStalkDimension` computes the
dimension there, and `geometricStalkDimension_iso_comp` transports it
back along the change of point.
