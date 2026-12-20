# Sign averaging for spin-weighted real rows

`integral_spinColumn_weighted` compares row integrals with an arbitrary
integrable right integrand $J$. Take $a>0$ and pairwise distinct positive
$d_i$. Let $s(w)$ be the continuous spin lift of the polar factor of
$B(a^2,w,\operatorname{diag}(d^2))$, normalized to one at zero, where
$B$ denotes `realExtendRow`. Write $U$ for its Clifford unit, $p$ for a
real-linear functional with complex values and $W(x)$ for `triangularWeight 2 x`.

Suppose $F,J$ are measurable, $J$ is integrable and

$$p(U(w))F(v)=\sqrt{W(u^2)}\,J(w)$$

whenever $B(a,v,\operatorname{diag}(d))$ and
$B(a^2,w,\operatorname{diag}(d^2))$ have singular frames with respective
positive singular values $u$ and $u^2$, with $u^2$ strictly increasing.
Then

$$p(1)\int F(v)\,dv=\sqrt{W(d^2)}\int J(w)\,dw.$$

This form of the comparison allows the right integrand to contain a spin
coefficient from prior integrations. The proof uses `spinColumnAverage`,
the average of $J$ over subsets of the $k+1$ coordinate reflections. The
first coordinate reflection negates the entire row. Each other reflection
negates the corresponding entry. Each preserves Lebesgue measure and
entrywise squares, so the average is measurable and has the same integral.

On a fixed fiber of the entrywise squaring map, conjugation of the bordered
matrix by a coordinate reflection corresponds to conjugation of the lifted
unit by a Clifford generator. This follows from `realSpinUnit_reflection`
by uniqueness of normalized lifts. Iterating in sorted order gives the
Clifford basis monomials. Thus `sum_realClifford_conjugate` replaces the
coefficient on the left by $p(1)$ times the normalized spin trace when the
right side is averaged. On the interlacing domain, `IsSpinColumn.trace_eq`
identifies this trace with the real column weight. The factorization of $W$
into the column and lower triangular weights now gives the required identity
by `integral_real_column_sq`.
