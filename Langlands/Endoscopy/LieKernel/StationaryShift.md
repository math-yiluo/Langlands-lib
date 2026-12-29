# Cancellation away from small gradients

These estimates implement the nonstationary part of the argument for Waldspurger's stationary phase formula (1995, VIII.1). Write $v=j(p)$ for the orbit variable and $w=\delta v$ for the gradient relative to the symmetric nondegenerate pairing $B$. The amplitude depends only on the norm of $v$.

Given $c$ with $\psi(c)\ne 1$, `shift_bound` finds a translation parameter $t$ with $aB(t,w)=c$ and $\|a\|\|w\|\|t\|\le D$ for nonzero $a,w$. The inverse of the map to the dual bounds $\|w\|$ in terms of the dual norm. Evaluate the functional on a vector detecting more than half its operator norm and rescale that vector.

`cancel_ball` assumes measure preserving translations whose displacement is bounded by $\|t\|\|v\|$ and whose phase increment differs from $B(t,w)$ by at most $M\|t\|^2\|v\|$. Fix a sufficiently small $d>0$. On the ball about $v$ of radius $d\|w\|$, the norm of the orbit variable stays constant. For $\|a\|\|w\|^2>C\|v\|$ with $C$ sufficiently large, the chosen translation preserves this ball and the scaled quadratic error lies in the kernel of $\psi$. The variation of the scaled linear term is bounded by $MdD$, also small enough to disappear under the character. The integrand gains the factor $\psi(c)$, so `cancel_translation` applies.

`localize_gradient` assumes that $\|\delta v\|^2\le\sigma\|v\|$ implies $\|v\|\le K$. Once $\|a\|$ and $\|a\|r^2$ exceed the common threshold $\max(C/\sigma,CK)$, both cases of this inequality give the cancellation bound whenever $\|\delta v\|>r$. Taking $d\|\delta\|<1$ keeps the gradient norm constant on each ball. The disjoint cover argument of `localize` therefore reduces the integral to $\|\delta v\|\le r$.
