# Volume of the integral restricted product

`Langlands.Stabilization.Descent.TamagawaProductStatement` gives the calculation
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.7.12(6), p. 906, using the local normalizations on pp. 904–905.

Let $J_i$ be finite discrete abelian groups with subgroups $K_i$, indexed
by an arbitrary set, and form their restricted product $A$ with respect to
$K_i$. Give the factors and the restricted product Borel Haar measures
$\nu_i$ and $\mu$. For finite nonempty sets $C_i$, suppose the identity
has mass $|C_i|^{-1}$ in $J_i$. Suppose $\nu_i(K_i)=1$ off a finite set
$V$ and normalize the global measure on one compact open subgroup by

$$
\mu(\prod_i K_i)=\prod_{i\in V}\nu_i(K_i).
$$

Enlarging $V$ to any finite $W$ preserves this normalization.
`Tamagawa.integralSubgroup K W` is the subgroup $K^W$ of $A$ with all
coordinates in the $K_i$ and those on $W$ equal to the identity. It is
compact open and has measure

$$
\mu(K^W)=\prod_{i\in W}|C_i|^{-1}.
$$

The statement also gives $\mu(K^W)\prod_{i\in W}|C_i|=1$ in real numbers,
as used by `TamagawaVolumeStatement`. The product formula follows by
comparing the two compact open subgroups through projection to the
coordinates in $W$.

In (6), $J_v=E(I^\star,G;F_v)$ and $C_v=(I^\star/\bar G^\star)(F_v)$.
Away from $V$, $K_v$ is the image of $E(I^\star,G;\mathfrak o_v)$ and
its unit volume is VII.7.12(1). On $V$ one may take $K_v=J_v$. The choice
there does not affect the subgroup $K^V$. The identification with these
cohomology groups, the local measures and the normalization of the global
Haar measure are inputs to the calculation.
