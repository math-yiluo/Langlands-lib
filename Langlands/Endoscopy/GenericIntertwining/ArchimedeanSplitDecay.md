# Power decay and the logarithmic moment for a split root

For the archimedean calculation in AGIKMS v3, §2.6, pp. 52–53, use the
pinned split chart of §2.7, Proposition 2.7.3. Write $q(x)$ for that
chart, $d$ for the real dimension of the field, and $H(x)=\log(1+\|x\|^2)$
for `Split.height`. This is the logarithm of the squared length of the
bottom row of $q(x)$.

`Split.UpperNorm a f` means that the norm of $f$ transforms on the left by
$\|u\|^a$ under $\mathrm{diag}(u,u^{-1})n(y)$. The exponent includes the
half modulus. `RealRoot.upperNorm` and `ComplexRoot.upperNorm` obtain
$a=d(1+\Re(s+v))$ from `UpperLaw` for a character of exponent $v$. The
proof uses `kernel_character` at $s+2$, so that the exponent $s-1$ in the
kernel formula becomes $s+1$ in the induction law.

For a continuous $f$ with this norm law, `UpperNorm.decay` bounds
$f(q(x))$ by $O(\|x\|^{-a})$ at infinity. Indeed, `SL2.chart_eq_lower`
reduces the remaining factor to the value on the lower unipotent at
$x^{-1}$, bounded by continuity at zero. `UpperNorm.integrable` gives
integrability for $a>d$ by the radial power integral.

`UpperNorm.moment` proves that for each $t$ the function
$$
 |H(x)-H(x+t)|\,\|f(q(x+t))\|
$$
is integrable for $a>d-1$. After translating to $y=x+t$, the logarithmic
factor is at most $6\|t\|/\|y\|$ when $\|y\|\ge 2\|t\|$ and $y\ne0$.
For each order of the two heights, apply $\log u\le u-1$ to the ratio
of the squared lengths and use the triangle inequality. This gains one
power of decay. The integrand is continuous on compact sets. This is the
moment used by `Split.Comparison.continued` for the target section.
