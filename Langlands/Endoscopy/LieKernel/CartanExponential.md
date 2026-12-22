# Haar measure on a regular centralizer and its Lie algebra

Let $F$ be a characteristic-zero nonarchimedean local field and $G$ an affine group scheme locally of finite type over $F$. Take $x\in\mathfrak g(F)$ with `Regular G x`. Thus the discriminant is nonzero and a maximal torus represents the centralizer. Write $T_x(F)$ for the stabilizer and $\mathfrak t_x(F)$ for the kernel of $\operatorname{ad}(x)$.

`CartanExponentialExistsStatement` asserts that each Haar measure $dt$ on $T_x(F)$ determines a unique additive Haar measure $dV$ on $\mathfrak t_x(F)$ satisfying [`CartanExponential`](Analysis.md), and conversely. On some open neighborhood of zero the exponential graph in $G$ has a unique value in $T_x(F)$ at every point. For each open neighborhood $W$ of zero contained there the equality is

$$
 dV(W)=dt(\exp W).
$$

The relation persists on multiplying both measures by any common extended nonnegative real scalar. For a finite positive scalar this again compares Haar measures. For zero and infinity the statement retains just the graph and mass conditions.

## Origin and scope

The normalization comes from J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), I.6(2), pp. 45–46, `waldspurger-1995-formule-des-traces-locale-lie`, SHA-256 `f4603dfb45b6415e23f06e48c0931c4712b01f1737e172c31c45ea5f8ba84e50`. In the nonstandard comparison this allows one to impose the matching of measures of *L’endoscopie tordue n’est pas si tordue* (2006 manuscript), §3.10 p. 39, `waldspurger-endoscopie-tordue-2006-manuscript`, SHA-256 `5d4b25c8b67140aad537efaba3fe509b842ea381c4c9d428f63560ac68a3daae`.

The two uniqueness assertions are derived from Haar proportionality and the positive finite mass of sufficiently small compact open subgroups. Only a local chart of a torus is required. The [small torus chart](../Weighted/TorusSmallChart.md) works in arbitrary residue characteristic.
