# Joint eigenfunctionals in elliptic coordinates

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.2.2, p. 444, describe the fixed split central quotient by scalar families, with the center acting by the infinitesimal characters. `PW.PaleyWienerEigenrowStatement` is a dual consequence of this kind of diagonal action, formulated directly for the uniform Paley–Wiener families of IV.1.3, pp. 429–430. It uses coordinate division for the passage to the quotient.

Let $L$ be a continuous complex linear functional on the Paley–Wiener space with common twist dimension $n$ and sizes $d_i$. Assume `PW.KillsCoordinates`, meaning that $L$ vanishes on each family $g_i(w)=w_j f_i(w)$ for $f$ and $g$ in the space. Then $L(f)$ depends only on $(f_i(0))_i$.

Suppose further that the sizes have finite sublevel sets. Let $\chi_i,\psi$ be complex functions on any set $Z$, with only finitely many indices such that $\chi_i=\psi$. Assume that for each $z\in Z$ and each $f$ one can find a single $g$ satisfying both
$$
 g_i(0)=\chi_i(z) f_i(0)\quad\text{for all }i,\qquad L(g)=\psi(z)L(f).
$$
This allows one to choose representatives of derivatives in a space of tests. No choice of a linear operator on the Paley–Wiener space is required. Then there is a unique finitely supported row $c$ supported on $\chi_i=\psi$ such that
$$
 L(f)=\sum_i c_i f_i(0)
$$
for every family $f$. In particular an empty fibre forces $L=0$. This assertion supplies the analytic step for an eigenfunctional whose split and central derivative relations are known.
