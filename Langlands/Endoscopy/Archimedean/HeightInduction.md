# Complex height twists and normalized induction

`HeightInductionStatement` isolates the ordinary induced representation calculation for the twist of elliptic parameters in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, p. 429. The source describes the action by imaginary parameters and the twist of the associated representation. The calculation here concerns the underlying group action and allows any complex parameter. It does not identify the twisted normalizing operators.

Let $P$ be a parabolic pair in a real reductive group $G$. Write $H$ for the group component of a `Height` on a twisted space over $G$. For $z\in\mathbb C^n$ put $\chi_z(g)=\exp(\sum_i z_i H_i(g))$. The statement asserts that $H$ vanishes on ${}^0G$ and that there exists a real-linear form $\mu$ on the split Lie algebra of the Levi with values in $\mathbb C$ given by
$$
\mu(Y)=\sum_i z_i H_i(\exp Y).
$$
For every Hilbert representation $\sigma$ of the zero Levi and every complex exponent $\nu$, let $I_\nu$ denote normalized induction from these data. There is a complex-linear isometric equivalence $e$ from the space of $I_{\nu+\mu}$ to the space of $I_\nu$ satisfying
$$
e I_{\nu+\mu}(g)x=\chi_z(g) I_\nu(g)e x.
$$
The isometry concerns the Hilbert spaces in the compact picture. The character need not have unit modulus on all of $G$. The statement also asserts a complex-linear equivalence between the spaces of bounded commuting operators of the two induced representations, as needed for the commutant test in `FullCommutant`.
