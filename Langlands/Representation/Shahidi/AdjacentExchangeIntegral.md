# The stabilized adjacent-rank exchange

Let the block ranks be $r=m+1$ and $r+1$. Use the same scalar additive Haar measure for the product measures on the intertwining and swapped radicals. For an open-cell seed with cutoff $\varphi$, assume the first representation is irreducible supercuspidal, both representations are smooth, and the second Whittaker coefficient has `HasWhittakerCompactScalarCover`. Fix a nonzero first Whittaker functional with the standard mirabolic pairing normalization for a quotient measure finite on compact sets and positive on nonempty open sets.

For a smooth test functional $l$ on the first block, `adjacentExchangeColumnIntegral` is

$$
I(P,l)=\int_{X\in P}\psi(-X_{r,1})\int_{G_r}W(g,X)\,d\eta(g)\,dX,
$$

with one-based indices and $W$ the `rectangularExchangeMellinKernel` for $l$ and the second Whittaker functional. Here $P$ is a compact open additive subgroup of the column space in the application and $\eta$ is `rectangularExchangePivotHaar`.

Given the weak intertwining integral of the seed and its Levi-stabilized swapped Jacquet value $y$, `exists_adjacentExchangeColumnIntegral` gives, at every sufficiently deep principal level, a vector $t$ satisfying `IsAdjacentKirillovTest`. For each prescribed compact set of columns there is a compact open subgroup $P$ containing it with

$$
y=\omega_1(-1) I(P,b(t,\cdot))\int \psi(-Z_{r+1,1})\varphi(Z)\,dZ.
$$

This follows from `exists_adjacentKirillovReplacement` and `exists_rectangularExchange_scalarIntegral_on`. The replacement permits choosing $P$ first and then the square threshold uniformly for $X\in P$. Continuity follows from smooth induction and uniqueness of the weak intertwiner. The measure-preserving column join and Fubini split the compact product truncation. Its conjugate character depends only on the first column, so the scalar square formula applies inside the column integral.
