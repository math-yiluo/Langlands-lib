# The positive loop quotient and its dimension

`Jets.exists_positiveQuotient` constructs the algebraic group in the
positive loop calculation of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §3.8, pp. 48–49. Let $f:G\to H$ be generically invertible between
smooth affine groups over $K[[X]]$, with $K$ algebraically closed and $H$
commutative. Write $L^+H(A)=H(A[[X]])$ and $J_nH(A)=H(A[[X]]/(X^n))$.

Choose $n=1+d$ with $d$ given by `deepLifting`. Form the smooth affine
commutative group $Q$ by dividing $J_nH$ by the image of $J_nf$. The map
$q:L^+H\to Q$ is reduction followed by the projection $\pi:J_nH\to Q$.
Every point over a Noetherian algebra lifts after a faithfully flat
Noetherian extension, first along $\pi$ by `lift_ff`, then to a positive
loop by `projectPoint_surjective`.

The map $q$ kills the image of $L^+f$. Suppose $q(y)=1$. After a faithfully
flat extension, the jet of $y$ comes from a jet of $G$. Lift the latter
to $z\in L^+G$. Then $y/f(z)$ has trivial jet, so the choice of depth
gives a positive lift $t$ of this ratio. Thus $tz$ lifts $y$. These
properties give `PositiveQuotient`, and `PositiveQuotient.ker_iff`
recovers the kernel equality over the original algebra.

Smoothness of $\pi$ gives lifts of tangent vectors to the jet group.
Lifting these points over the dual numbers to positive loops gives the
remaining hypothesis of `Differential.lieColength_eq`. Hence the length
of the cokernel of the integral Lie map equals the dimension of the Lie
algebra of $Q$. This calculation works over any field $K$ and gives
`Jets.exists_positiveQuotient_rank`. Over an algebraically closed field
`Jets.exists_positiveQuotient` uses smoothness of $Q$ to identify the
latter dimension with its topological Krull dimension.
