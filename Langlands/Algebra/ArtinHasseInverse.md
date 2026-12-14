# Inversion on nilpotents

For a prime $p$ and a coefficient map $a:\mathbb Z_p\to R$ into a commutative ring, `inverseValue a u hu` is the unique nilpotent $x$ with Artin–Hasse value $E_p(x)=u$, where `hu` proves that $u-1$ is nilpotent. `map_inverseValue` expresses compatibility with ring homomorphisms.

This is a finite lifting argument derived from `value_eq_sum` and `series_linear`. If nilpotents $x,y$ belong to an ideal $I$, then
$$ E_p(x)-E_p(y)=(x-y)(1+z),\quad z\in I.$$
Indeed, truncate both sums at a common bound. For degrees at least two, the difference of the powers is divisible by $x-y$ with a quotient in $I$, as seen by writing $x^{i+2}-y^{i+2}=x(x^{i+1}-y^{i+1})+(x-y)y^{i+1}$. The linear coefficient is one. Taking the nilradical for $I$ proves injectivity by unit cancellation.

For existence, take $I=(u-1)$. Start at zero and replace $x$ by $x+e$ with $e=u-E_p(x)$. The factorization shows that the new error is $-ez$ with $z\in I$. Thus the error acquires a further factor of $u-1$ at every step and vanishes after finitely many steps. Naturality follows from injectivity and `map_value`.
