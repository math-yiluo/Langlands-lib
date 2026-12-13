# Finite regularity in a squared variable

`Langlands.Analysis.exists_contDiff_of_even_sq` gives a global, jointly
$C^n$ extension of $f(x,\sqrt s)$ from $s\ge 0$ to all real $s$, for any
natural number $n$. The real parameter space can be any normed space, the
target any real Banach space, and $f$ must be smooth and even in the final
real coordinate. The extension may depend on $n$. This is an auxiliary
calculus result for the angular integral in `RankOneOrbitalProfileStatement`.

## Smooth division and evenness

By the fundamental theorem of calculus on $t\mapsto f(x,tr)$,

$$f(x,r)=f(x,0)+r\int_0^1 Df(x,tr)(0,1)\,dt.$$

The integral is jointly smooth by `contDiff_intervalIntegral_of_joint`.
Apply this division twice and average the resulting expressions for $r$
and $-r$. Evenness leaves $f(x,0)+r^2 g(x,r)$, where $g$ is smooth and
even. Iteration gives

$$f(x,r)=P(x,r^2)+(r^2)^{n+1}g(x,r).$$

Here $P$ is built by multiplying by the last variable and adding smooth
functions of $x$ at each step. The proof uses only its joint smoothness.

## The remainder across zero

Take $G(x,s)=P(x,s)+s^{n+1}g(x,\sqrt s)$ on the whole line, with Lean's
real square root equal to zero on negative arguments. The negative side
therefore uses $g(x,0)$ in the last term. The formula agrees with the
required data by the square of the square root on $s\ge 0$.

`contDiff_pow_sqrt_aux` proves joint $C^n$ regularity of the remainder by
induction, allowing arbitrary smooth $g$. Continuity starts the induction.
At the next step set $r=\sqrt s$. For $s\ne 0$ the derivative of
$s^{n+2}g(x,r)$ in the direction $(v,b)$ is

$$s^{n+1}\left(sDg(x,r)(v,0)+\tfrac r2Dg(x,r)(0,b)+(n+2)b g(x,r)\right).$$

Indeed $s/(2\sqrt s)=\sqrt s/2$ also holds for negative $s$ with Lean's
zero inverse. At $(x,0)$ the derivative is zero since one can factor out
$s$, bounded in absolute value by the norm of the increment, and the
remaining factor is continuous and vanishes there. The displayed derivative
thus holds everywhere. The induction hypothesis applies to the two smooth
operator-valued functions given by the first derivative term without its
factor $s$ and by the last two terms together. A linear isometric change
of universe via `ULift` permits the same induction for arbitrary target
and parameter universes.
