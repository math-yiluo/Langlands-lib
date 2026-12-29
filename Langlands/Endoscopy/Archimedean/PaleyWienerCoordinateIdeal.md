# Restricting an elliptic Paley–Wiener family to a coordinate subspace

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.3, pp. 429–430, give the uniform estimates used here. IV.2.2, p. 444, describes the cuspidal space modulo the fixed split center by rapidly decreasing scalar families. Passing from a family of twists to its value at zero is the corresponding restriction on elliptic coordinates. The following analytic assertion about its kernel is derived from hyperplane division and extension by normalized Paley–Wiener functions.

`PW.uniformData n d` assigns the common parameter space $\mathbb C^n$ and sizes $d_i\ge 0$ to an arbitrary index set. Suppose $f=(f_i)$ satisfies the entire and uniform growth conditions `Full` of type $r\ge 0$. Fix a set $t$ of coordinate indices and $s>r$. Then `PW.PaleyWienerCoordinateIdealStatement` identifies vanishing on $z_j=0$ for all $j\in t$ with a decomposition
$$
 f_i(z)=\sum_{j\in t}z_j q_{j,i}(z)
$$
where each family $q_j$ satisfies `Full` of type $s$ for the same sizes. The assertion includes the empty set of coordinates and dimension zero. For all coordinates together it describes the kernel of evaluation at zero, so any functional annihilating the coordinate multiples factors through the values at zero.

One can successively set coordinates to zero and multiply by a normalized profile in the removed variables. Each difference vanishes on a single hyperplane. A uniform estimate for division by its equation keeps each quotient within the enlarged radius.
