# Bounding a Harish-Chandra parameter by central eigenvalues

`CentralSizeStatement` is a derived algebraic estimate for the spectral decay
argument in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, V.1.2, pp. 470–471. Central differentiation of the test can only
supply powers of central eigenvalues. This estimate lets such powers control
a prescribed size of the infinitesimal parameter.

Fix a finite-dimensional complex Lie algebra $L$, a split Cartan subalgebra
$H$ in the sense of `IsSplitCartan`, and any complex seminorm $q$ on $H^*$.
There are a finite subset $s$ of the center of $U(L)$ and a positive real $C$
such that for every parameter $\Lambda$ and central character $\chi$ related
by `IsHarishChandraParameter`, some $z\in s$ satisfies

$$
1+q(\Lambda)\le C|\chi(z)|.
$$

Here the relation uses the mirror Verma right ideal at $\Lambda+\rho$ for
a choice of regular chamber. Both $s$ and $C$ are uniform in this choice and
in the pair $(\Lambda,\chi)$. The selected element $z$ can vary with the pair.
The statement does not prescribe a comparison of any particular elliptic
and imaginary coordinates with $q$ or assume a growth bound for characters.
