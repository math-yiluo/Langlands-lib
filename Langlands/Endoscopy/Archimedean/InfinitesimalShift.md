# Change of infinitesimal parameter under a character

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2 p. 429, attaches an infinitesimal parameter orbit to the inducing discrete series. IV.1.4 p. 433 uses the norm of a representative for the index size. In the first reduction of IV.1.6 p. 438 a character multiplies the action. `InfinitesimalShiftStatement` gives the parameter calculation underlying the change of size in this reduction, on a fixed real reductive group such as an inducing Levi.

For a continuous complex multiplicative character $\mu$ there is a complex linear functional $\eta$ on the complexified Lie algebra. It vanishes on brackets, and its value on $1\otimes X$ is the derivative at zero of $t\mapsto\mu(\exp(tX))$. Fix two admissible Hilbert representations $\pi,\sigma$ and a continuous complex linear equivalence $e$ satisfying
$$
\sigma(g)e(v)=\mu(g)e(\pi(g)v).
$$
If the enveloping center acts by $\chi$ on the Harish-Chandra module of $\pi$, then it acts by a character $\chi'$ on that of $\sigma$. For each Harish-Chandra parameter $\Lambda$ of $\chi$ on $H$ in the convention of `IsHarishChandraParameter`, a parameter of $\chi'$ is $\Lambda+\delta$ with $\delta=\eta|_H$. The positive sign comes from differentiating the multiplier on the right side of the displayed identity. The shift by the half sum of positive roots is the same in both parameters.

For any linear coordinate map $j$ into a complex normed space,
$$
\big|\,\|j(\Lambda+\delta)\|-\|j(\Lambda)\|\,\big|\leq\|j(\delta)\|.
$$
For fixed $\mu,H,j$ the bound is independent of both representations. This estimate compares these chosen representatives. Passing to orbit norms uses Weyl-invariant coordinates and comparing different Levis requires compatible choices of coordinates. Neither choice is part of the assertion.
