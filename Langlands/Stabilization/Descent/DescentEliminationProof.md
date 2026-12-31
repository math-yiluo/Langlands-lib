# Proof of elimination by the Weyl orbit count

`descentElimination` follows Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, VII.8.2, pp. 917–918, using the count in
VII.5.1, p. 812.

## Fibre count

Fix the rational representative $d$. The data in `Family.Forget` give a
Weyl action on the relevant indices $h$ for $d$ and a surjection $q$ to
`Expansion.Index`. For $j=q(h)$ write $D_j=q^{-1}(j)$. By `orbit` this
fibre is the orbit of $h$. The orbit–stabilizer equivalence gives
$|D_j||\operatorname{Stab}(h)|=|W^{\bar G}|$.
The supplied stabilizer homomorphism is onto $\operatorname{Out}(j)$.
The first isomorphism theorem identifies the quotient by its kernel
with that group. The kernel bijection with the Weyl set for $h$ gives
$$
|D_j|\,|W^{\bar H_h}|\,|\operatorname{Out}(j)|=|W^{\bar G}|.
$$
This step uses only the action and fibre data, independently of the
coefficient comparison.

## Weights and evaluations

For a listed datum, `Expansion.Ordinary` identifies the coefficient with
`Coefficient.kottwitzCoefficient` and sets the ambient Tamagawa number
to one. Hence $i(j)=\tau(j)^{-1}|\operatorname{Out}(j)|^{-1}$. For the
principal term both factors are one by definition. The outer group is
finite by the surjection from the finite stabilizer and contains the
identity. Cancel its order in the count above and use `measure` to
replace the Tamagawa number of $h$ by $\tau(j)$. This gives

$$
|D_j|\,\tau(\bar H_h)^{-1}|W^{\bar H_h}|
= |W^{\bar G}|\,i(j).
$$

Fix the auxiliary representative $u$ and test $f$. This allows the
expansion and transfer to use the level for $u$ of VII.7.1, p. 872.
Apply `DescentIdentityStatement` at $f$ and write
$b(j)=E.\mathrm{transfer}(j)(f)$. The test compatibility hypothesis
identifies the unipotent evaluation at $h$ in `Family.X` with $b(q(h))$.
Group `Family.X` by $q$ using `Fintype.sum_fiberwise`.
After multiplying the sum over $D_j$ by $|D_j|$, each summand equals
$|W^{\bar G}|\,i(j)b(j)$. The finite fibre is inhabited by surjectivity,
so cancelling $|D_j|$ gives exactly this value for its sum. Summing over
$j$ yields $X[d,u]=|W^{\bar G}|\,E.\mathrm{endoscopic}(f)$.
The last implication substitutes the assumed ordinary stabilization
equality to obtain the same formula with $E.\mathrm{invariant}$.
