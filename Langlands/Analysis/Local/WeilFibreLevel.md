# Level translations of fibre measures

Let $J$ be a closed normal subgroup of $G$ with Haar measure giving $K\cap J$
mass one for an open subgroup $K$ of $G$. For $k\in K$, `kernelRightConj`
is the continuous automorphism $j\mapsto k^{-1}jk$ of $J$. Its pushforward
of Haar measure is Haar and agrees on $K\cap J$, hence equals the original
measure.

For `IsWeilFibration` with kernel $J$ this gives equivariance of the fibre
kernel under right translation by $k$. Lift a measurable nonnegative function
$u$ on $T\backslash G$ to $f$ on $G$ using a normalizing density along $T$.
Then $x\mapsto f(xk)$ lifts the right translate of $u$. Its average over
$xJ$ equals the average of $f$ over $xkJ$ by the conjugation identity above.
Apply `lintegral_fibre` at $g$ and $gk$ to deduce that the integral of the
translated test on the first fibre equals that of the original test on the
second. Applying this to indicators proves `kernel_mul_level` at every lift.

This is the measure transport needed for level-invariant orbital tests on
the multiplier quotients of the similitude group products of Kottwitz (1986,
§4, pp. 249–250) and Clozel (1990, §6.1, pp. 282–285).
