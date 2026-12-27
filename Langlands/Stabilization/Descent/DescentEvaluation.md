# The first evaluation on the auxiliary quotient

`DescentEvaluationStatement` is a conditional form of the corollary of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.7.2, p. 873. It uses the auxiliary quotient and weighted summands of VII.7.1(3), p. 872. Fix a local class $d_V$. In the notation of VII.7.2(1) let $J=J(H)$, $D=\dot D_F[d_V]$, $\Delta=\sum_{j\in J}\delta_j[d_V]$ and $y_0=\bar f[d_V]$. In Lean $y_0$ is the image of the old test under the matching transfer to the common orbital quotient `B.Q`. Regular rows determine the old transfer values.

## Comparison at a single pair

Let $W$ range over finite sets of places ordered by inclusion. The formula concerns sufficiently large $W=V'$. The group `U W d` indexes the auxiliary quotient for $d$, and `L W d` provides the transfer with normalization indexed by $u$. Write $y_{d,u}$ for that transfer applied to the test of `Y d`. In the notation of `DescentAuxiliary.summand` the element $a_{d,u}$ is $y_{d,u}$ multiplied by the character of the representative in the model group $I$ and the weight of `Y d`. For nonempty $J$ we require that these two scalars equal $\omega(s_{d,u})$ and $\omega(h_d)$ on the respective adelic completions. Both completions can depend on $W$.

`DescentEvaluation.Comparison` requires that the completions be one on $V$ and outside a finite set. It uses the row transport laws for the new and old transfers together with the matching germ changes of `DescentInvariant.LocalProducts`. With row scalar $ci^{-1}g^{-1}$, the twisted and descended products change by $g$ and $ci^{-1}$ respectively. For each $j$, the *new* germs in that comparison must admit the common perturbation and lift data of `DescentSpecialization.Arguments.Comparison` from VII.6.10, pp. 868–871. The outside local characters are evaluated on the components of $s_{d,u}h_d$. The conclusions for each pair are

$$\Delta y_0=\left(\sum_j\delta'_j[d,u]\right)y_{d,u},\qquad
\delta'_j[d,u]=\omega(s_{d,u}h_d),\qquad \Delta y_0=|J|a_{d,u}.$$

## Normalization and empty sets

The input for nonempty $J$ includes an identification of $P_0$ with $J$ as in VII.6.4 and VII.6.6. For empty $D$ use the vanishing of $\Delta$ from VII.6.9. For empty $J$ use the eventual vanishing of the auxiliary sum from VII.7.1. In this last case no comparison data are required. The resulting equation for large $W$ is

$$\Delta y_0=\frac{|P_0|}{|D|}\sum_{d\in D}\frac{1}{|U[W,d]|}\sum_{u\in U[W,d]} a_{d,u}.$$

For empty $D$ the sum is zero and Lean uses division by zero equal to zero. The mathematical assertion in this case is the vanishing of the left side. The local laws, the global comparison inputs and the two vanishing results remain hypotheses. The five named statements on germs, rows, limits, invariance and specialization specify the intermediate results used here. This calculation needs no Tamagawa normalization.
