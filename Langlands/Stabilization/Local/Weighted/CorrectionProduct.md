# Prime coefficients and the uncorrected Levi weights

In Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.5, pp. 194–195, the weight multiplying the
orbit integrand is the value at zero of a product of families.
The factor $v_P(g;\lambda)$ is independent of the central
perturbation. `PrimeWeights` isolates the following uncorrected
weight identity used in deriving that product description,

$$
 w_L=\sum_{Q:\,\mathfrak a_Q=\mathfrak a_L} v'_Q(0).
$$

Here the faces index parabolics containing the initial Levi.
`comparisonPrime` applies to any chamber family $v$. It evaluates
the alternating prime formula `dPrime` by the limit at zero through
`primeRegular`, with the Euclidean Gram volumes and parameter
$i\Lambda$ of `GMFamily`. The function `w` is indexed by the image
of the face space map, so each Levi is counted once. A face with
a different Levi contributes zero to the displayed sum.

This is a condition on the representation of the weights by $v$.
It involves neither root correction factors nor orbital integrals.
On a Levi face $S$, the same condition uses the smaller root set
and the family $P\mapsto v_{S\cup P}$.
