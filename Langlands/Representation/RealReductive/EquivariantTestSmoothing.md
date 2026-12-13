# Smoothing equivariant families of tests

`OrderZero.continuous_pairing_zero` transfers vanishing against a locally
integrable function $D$ from smooth compactly supported families to continuous
compactly supported families. The group $H$ is a second countable Hausdorff
real Lie group modeled on a finite-dimensional space, with left Haar measure.
The families are complex linear maps from a representation $E$ of $K$ and
intertwine its action with left translation through a homomorphism $j:K\to H$.
This is an internal approximation lemma for the passage to character integrals
motivated by Harish-Chandra, *Discrete series for semisimple Lie groups II*
(1966), Theorem 9 and its corollary, pp. 51–52.

Choose a decreasing neighborhood basis at the identity. Intersect each member
with a fixed compact neighborhood $C$ and choose a smooth nonnegative bump
inside the intersection, equal to one at the identity. Normalize it to give
$a_n$ with $\int_H a_n(y^{-1})\,dy=1$. The same identity holds for its norm.
For the original continuous family $F$ put
$$
 A_n(x)(g)=\int_H a_n(y^{-1}g)F(x)(y)\,dy
          =\int_H a_n(y^{-1})F(x)(gy)\,dy.
$$
The first expression gives smoothness by `smoothCompactKernelConvolution`
and vanishes outside $\operatorname{tsupp}(F(x))C$. The second follows by
left translation and shows equivariance. By continuity at $g$, the normalized
average tends to $F(x)(g)$. Its norm is at most a global bound for $|F(x)|$.
For fixed $x$, multiplying this bound by $|D|$ on the displayed compact set
and taking zero elsewhere gives an integrable majorant. Dominated convergence
now passes the zero integrals for $A_n(x)D$ to the limit.
