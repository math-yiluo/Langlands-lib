# The scalar–unitary product of a similitude group

`scalarSimilitude` sends invertible scalars in the similitude group through a
homomorphism whose multiplier is the square map. The image commutes with every
similitude. `scalarUnitaryProduct` multiplies this scalar and the unitary factor.
A pair in its kernel has square-one scalar and the inverse of that scalar as its
unitary component. The product has exactly the similitudes with square multiplier
as its image. If the multiplier is `a²`, division by `scalarSimilitude a` leaves an
element of the multiplier kernel, which is the unitary group.

`rational_isSquare_of_local` proves that a rational number square in `ℝ` and every
finite completion of `ℚ` is a rational square. The real square is nonnegative. At a
finite prime the rational completion is `ℚ_p`, and the additive valuation of its
square is twice the valuation of a square root. Nonnegativity and even valuations
are sufficient by `Rat.isSquare_iff_even_factorization`.
`mem_scalarUnitaryProduct_range_of_local` applies this criterion to the multiplier of
a rational similitude. Diagonal base change carries its multiplier to the same
rational scalar in each completion. The resulting rational square root is a unit
because the original multiplier is a unit.
`mem_scalarUnitaryProduct_range_iff_adeles` gives the diagonal statement for the real and
finite adelic points. Each finite evaluation maps a finite adelic square root to a root
in the corresponding completion. In the reverse direction, a rational square root
maps to a root in both adelic factors.

This formalizes the scalar-square calculation of Clozel (1991), (5.13)–(5.14),
printed p. 136, and the rational multiplier step of Lemma 5.8, printed p. 137.
The source is `clozel-1991-selfdual-galois`, SHA-256
`9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`.
