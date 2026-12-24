# The transverse space at a rational triple

Let $k$ have characteristic zero and a $T_1$ topology making it a topological
ring. Let $L$ be a finite-dimensional Lie algebra over $k$ with the module
topology. For an $\mathfrak{sl}_2$ triple $(h,z,f)$ in $L$,
`NormalSliceStatement` supplies a complement $W$ to $[z,L]$ with a basis
$b_i$ satisfying $[h,b_i]=-m_i b_i$ for natural numbers $m_i$.
For $w\in W$ sufficiently close to zero, if $w\ne 0$ and $z+w$ occurs as
the raising element of another triple, then the rank of its adjoint map is
strictly greater than that of $\operatorname{ad} z$.

This derives a transverse form of the positive weight inclusion in
Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques*
(1995), IV.3, pp. 55–56. Integral weight vectors span $L$, and every
positive weight maps to zero in $L/[z,L]$. Lifting a quotient basis from
the remaining weights gives the complement. The final assertion is the
rank increase of `RankJumpStatement` for that complement. It is useful
for induction on the dimension of the adjoint kernel.
