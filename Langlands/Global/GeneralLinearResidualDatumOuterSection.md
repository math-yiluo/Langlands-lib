# Adjacent restriction at fixed complementary Levi coordinates

For the block shape of a tuple of degrees $m_i$ with $\sum_i(m_i+1)=n+1$,
`adjacentOuterSection` first translates the input by an adelic block
diagonal matrix $M$ on the left. It restricts to the block formed by merging
positions $j,j+1$, with a standard compact point on the right, and twists by
the determinant norm to `adjacentSwapRestrictionExponent`.

`adjacentOuterSection_isSection` assumes that the original input is a block
section with cuspidal factors $T_i$ and that $M_j=M_{j+1}=1$. The result
is a two-block section for the arguments $T_j$ and $T_{j+1}^\vee$ of
`IsSection`, whose second inducing factor is the dual of the second argument.
The complementary coordinates of $M$ may be arbitrary.

This extends the slice computation of `GeneralLinearAdjacentSwapSectionSlice`.
Left translation preserves smoothness at infinity by `smoothFunctions_mul_left`,
preserves the finite level, and maps the span of compact translates linearly
onto the translated span. The Levi normalizes the unipotent radical. The
regularity and unipotent invariance lemmas for `adjacentSwapTwistedRestriction`
therefore apply. For the normalized slice, the half-modulus identity in
`normalizedLeviSlice_twistedRestriction` leaves a constant $\delta_B(M)^{1/2}$
times the pullback of an original slice under $z\mapsto M\,\iota(z)$.
Here $\iota$ inserts the two variables at the active positions. On each
product of cusp forms the complementary evaluations contribute a scalar,
so the pullback lands in the required span. The identification of the
double dual with the original realization uses `dualRealization_dualRealization`.
