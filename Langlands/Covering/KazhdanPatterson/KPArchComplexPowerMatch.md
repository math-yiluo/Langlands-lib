# Matching radial convolution powers at a complex place

For a complex place of the number field and any rank $r$, `powers_match`
proves `kpTracePlaceMatch` on the star with trivial sign for every rational
matrix $x$ with regular semisimple $x^n$. The linear test `linearPower` is
the pullback of the $(j+1)$-fold convolution power of `radialSource` by
the complex linear model. The test `coverPower` is the anti-genuine extension
of the $(j+1)$-fold convolution power of `radialTarget` multiplied by
$n^{-rj}$. The two convolutions are taken on the complex linear group with
the same arbitrary Haar measure. These choices work for all $j\geq 0$ and
every real cutoff parameter.

Regularity of the power passes to the complex model by separability under
coefficient maps. In `diagonalize_regular_power` we first diagonalize this
power with distinct entries using `WeylTorus.exists_mul_eq_diagonal_mul`.
The original matrix commutes with its power, so is diagonal in the same
basis. Its diagonal entries are units and their $n$-th powers are distinct.

The matching identity then follows from `radial_powers_orbital`. The complex
Weyl factor agrees with the trace place factor by `weyl_linearModel`, and
`coverIntegral_eq` converts the star integral to the linear integral on
powers. Moving the dilation scalar inside that integral gives precisely the
chosen cover test. This proves the identity for every regular right invariant
measure on the centralizer quotient of the original matrix.
