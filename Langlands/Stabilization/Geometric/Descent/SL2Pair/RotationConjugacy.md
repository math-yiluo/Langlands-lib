# Integral matrices in the real quarter-turn class

This arithmetic calculation concerns the support of the rational index
in Arthur, *A stable trace formula II*, §1, (1.4), for the [quarter
turn](Jordan.md) $J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$.

Over a field, let $x=\left(\begin{smallmatrix}a&b\\c&-a\end{smallmatrix}\right)$
have determinant one. Given $b=r^2+s^2\ne 0$, `rotationConjugator` is

$$g=\begin{pmatrix}r&s\\(-s-ar)/b&(r-as)/b\end{pmatrix}.$$

Its second row is determined by the first row of $gJ=xg$. The relation
$-a^2-bc=1$ gives the second row of the equality and $r^2+s^2=b$ gives
$\det g=1$. Conversely, multiplying out $gJg^{-1}$ for a determinant-one
matrix with first row $(r,s)$ gives trace zero and upper right entry
$r^2+s^2$ (`rotation_entries_of_isConj`).

`isConj_rotation_of_integral` treats $x\in SL_2(\mathbb Q)$ with integral
entries and real $SL_2$ conjugacy to $J$. The converse calculation over
$\mathbb R$ gives trace zero and $b\ge 0$. The determinant excludes
$b=0$. In the integers, $a^2\equiv -1\pmod b$. Mathlib's
`Nat.eq_sq_add_sq_of_isSquare_mod_neg_one` supplies an expression of
$b$ as a sum of two natural squares. Casting to the rationals gives the
required determinant-one conjugator.
