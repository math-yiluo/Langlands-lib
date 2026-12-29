# Two row degrees for a multipliable root

This internal calculation combines the real Fourier moments of `ArchimedeanWallHeisenberg` and the planar scalar of `ArchimedeanWallComplexScalar`. It is motivated by the unnormalized integral in AGIKMS, Appendix A.6, p. 151. In compact coordinates the two rows of a special unitary matrix simplify on adding the identity matrix. The calculation first keeps the translation, then removes it by finite differences.

Write $F_m$ for `centered` and $P_{p,q}$ for `momentScalar`. The proposed multiplier for degrees $p,q$ of the two translated rows is

$$
T_{p,q}=4\cdot 2^{p+q}F_{m+p-q}(s+1+p+q)P_{p,q}(s+p+q).
$$

To describe a row with $k$ translated and $p$ ordinary factors, `blend` uses

$$
B_m(k,p)=\frac{\prod_{i<k} 2(s+i)\prod_{j<p}(s-2-m-2j)}
{\prod_{l<k+p}(s+2+m+2l)}.
$$

Suppose $e$ has parity $m+1$. For nonreal $s$ with positive real part, `shifted_eq` proves

$$
T_{p,q}= C_{m,e}(s) B_m(p,0) B_{-m}(q,0)
$$

with $C$ the `constantMode`. Increasing $p$ uses the `up` recurrence for the centered moment. The planar ratio at $t=s+p+q$ is $(t-q)/(t+1)$ by shifting the two falling products. This leaves the ratio $2(s+p)/(s+2+m+2p)$. With $p=0$, increasing $q$ uses `down` and $P_{0,q}(t)=\pi/t$. The constant term is `constantMode_eq`.

For nonreal $s$ one has $B_m(k+1,p)-B_m(k,p)=B_m(k,p+1)$ by the common denominator. `translate` proves the corresponding recursion with translation by a scalar $a$. Applied twice to a complex linear functional on a commutative complex algebra, `unshift_rows` deduces the moments of $u^p v^q$ from those of $(u+a)^k(v+b)^l$. The new scalar multiplying $a^p b^q$ is `eigenvalue`, namely

$$
C_{m,e}(s) B_m(0,p) B_{-m}(0,q).
$$

Each last row factor has product one at $s$ and $-s$ by reflection of the numerator. Consequently `opposite` gives the same reciprocal two-grade density as on constants at every nonreal $s$. The finite products also give meromorphicity under analytic substitution and continuity off the real axis. These statements evaluate scalars independently of their realization by a group integral.
