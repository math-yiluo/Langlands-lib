# Periods on a finite free lattice

These lemmas relate the periods of a finite order endomorphism $f$ to the totient condition in `WaldspurgerBound`. If a nonzero vector is killed by $\Phi_m(f)$, it stays nonzero on tensoring with $\mathbb Q$. Irreducibility of the cyclotomic polynomial and Cayley–Hamilton force $\Phi_m$ to divide the rational characteristic polynomial. Comparing degrees gives $\varphi(m)\leq\operatorname{rank}M$. In particular, a prime $p$ with $\varphi(p)>\operatorname{rank}M$ cannot divide the order of $f$, by taking a power of order $p$ and applying the cyclotomic argument.

For `exists_short_period`, take stable subgroups $U,V$ with some element of $U$ outside $V$. Assume that for $x\in U$ and $k$ dividing the order of $f$, membership of $kx$ in $V$ implies membership of $x$ in $V$. Choose the least positive divisor $m$ of the order fixing such an element $y$ under $f^m$. For every proper divisor $d$ of $m$, summing the $f^d$ orbit over $m/d$ terms gives an element of $V$ by minimality. If $f^dy-y$ lay in $V$, the sum would equal $(m/d)y$ modulo $V$, a contradiction.

Applying each $f^d-1$ successively preserves all the needed properties of $y$. The resulting vector is nonzero and killed by $\Phi_m(f)$, since $X^m-1$ divides $\Phi_m(X)\prod_{d\mid m,\,d<m}(X^d-1)$. This bounds the totient of the chosen period.
