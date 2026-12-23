# The outside operator on a fixed compact orbit piece

This internal computation for the component comparison in the setting of
AGIKMS, Appendix B, takes place before passage to the Jacquet module.
Suppose $H$ is locally compact, nonarchimedean, Hausdorff and $\sigma$-compact,
$P=P_s$ and $Q$ are closed, and $Q\backslash H$ is compact. Realize the
restriction of the full representation as smooth induction of a smooth
complex representation $\sigma$ of $Q$. Use the saturated filtration of
`ComponentSaturation` at a fixed orbit with representative $Qw^{-1}$.

`fixedPair` makes the consecutive opens into an `OpenOrbitSupportPair`
using `fixed_diff`. Compactness of the quotient turns every upper-step
vector into a section of compact support modulo $Q$. Restriction sends
$f$ to the function $b\mapsto f(w^{-1}b)$ on $P$. The open support pair
restriction theorem gives surjectivity and identifies the kernel with the
preceding step. Thus `orbitEquiv` identifies the grade with compact induction
from the stabilizer of $Qw^{-1}$ in $P$, with the coefficient action through
$b\mapsto w^{-1}bw$.

The outside vanishing condition of `orderedFlag` gives an operator on the
grade. `orbitOperator` transports it along the equivalence. Suppose the
outside action on the inducing realization is $f(x)\mapsto B(f(\theta x))$.
`exists_corrections` uses fixedness of the coset orbit to write
$\theta(w^{-1})=y w^{-1}a$ with $y\in Q$ and $a\in P$. For any such
choice, `orbitOperator_eval` gives the action on orbit sections as
$$
 k(b)\longmapsto B\bigl(\sigma(y)k(a\theta(b))\bigr).
$$
Indeed, lift $k$ by restriction, apply the outside action at $w^{-1}b$,
and use left covariance for $y$. This keeps track of both corrections even
when the chosen representative itself moves.
