# Scalar exchange with a Whittaker functional

`rectangularExchangeScalarSlice` is the scalar integrand on the product of the square target coordinate $B$ and the intertwining coordinate $Z$, with the other target columns $X$ fixed. The first linear functional is arbitrary and the second is a Whittaker functional. For a section with `IsRectangularExchangeSeed`, smooth inducing representations and first central character $\omega_1$, assume integrability of the complementary Mellin kernel $W(g,X)$. Then `rectangularExchangeScalarSlice_integral` gives joint integrability and integral

$$
\omega_1(-1)\left(\int W(g,X)\,d\eta(g)\right)
\left(\int \psi(-Z_{\mathrm{last},0})\varphi(Z)\,dZ\right).
$$

The proof uses the pivot and affine changes of variables of `RectangularExchangeWeakIntegral` at the level of scalar functions. The singular pivot gives zero, the invertible pivot contributes the determinant density, and the affine change supplies the remaining determinant factor. Reassociating the product measures and joining the rows restores the original intertwining coordinate.

`rectangularExchange_eval_linear` identifies the evaluation of a representing vector by any linear functional when the scalar integral is absolutely convergent. It uses uniqueness of the weak intertwiner and `shahidiIntertwining_eval_linear`.

`exists_rectangularExchange_scalarIntegral_on` applies these results to an irreducible supercuspidal first block with a smooth dual vector and a second Whittaker coefficient admitting `HasWhittakerCompactScalarCover`. For $X$ in any compact set, the square integral of the resulting functional on the actual intertwiner equals the displayed product on every truncation containing a single compact square threshold. Fubini gives scalar convergence for almost every $B$, sufficient for evaluating this integral even when the Whittaker functional is nonsmooth. Outside the compact image of the pivot, column and cutoff supports under `rectangularExchangeTargetSquare`, the scalar slice vanishes pointwise. This yields the common threshold without requiring smoothness of the product functional.
