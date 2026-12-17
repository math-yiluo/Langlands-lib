# Whittaker comparison from the GL inversion coefficients

This is a conditional specialization of AGIKMS, arXiv:2410.13504v3,
Theorem 1.8.1 on p. 27, Proposition 2.1.7 on p. 38 and §2.4 on
pp. 42–44. Work with p-adic GL, a block shape $B$, a block permutation
$w$ and irreducible tempered blocks $\pi_i$.

`BlockLine.Operators` contains the rational families $J,R$ in a
`BlockLine.Presentation` and the corresponding forward and dual pair
polynomials. `Operators.of_value` constructs these data for **any**
Library normalized value at zero. Its presentation already supplies
the forward pairs. For the dual pairs take the reversed entries in a
`PairTable` and use symmetry. `Operators.exists_of_tempered` applies
`NormalizedIntertwining.temperedHolomorphy` at zero, using admissibility
from temperedness and the weak chamber inequalities with equality. This
gives data with nonzero normalized value at the origin.

`Operators.Evaluations` specializes `Lift.Evaluations` to these families
on $s_i(t)=d_i t$. It uses `BlockModels.atParameter`, so the target
of the operator is induced from the Weyl translate on the original
inducing space, after undoing the permutation on the output. It takes
as inputs a Jacquet continuation on the source, meromorphic evaluations
of the unnormalized family, continuity of the normalized evaluations at
zero, and the equation near an initial point
$$
\left(\prod_{a\in l} C_a(t)\right)\Omega_{w,t}(J_t f)=\Omega_t(f),
$$
where the $C_a$ are the pair gamma expressions in `BlockLine.coefficient`.
These hypotheses concern the supplied Whittaker functionals. Existence
of such evaluations for the specified Jacquet choices requires separate
representation-theoretic arguments.

For a list $l$ enumerating the inversions once each and slopes positive
on inversions, `Operators.scaled` proves
$$
\left(\prod_{a\in\operatorname{inv}(w)} A_a\right)
 (\Omega_{w,0}\circ R_0)=\Omega_0
$$
with `blockRatio` for $A_a$. The finite product of the coefficient
expressions is meromorphic. `Presentation.normalization` supplies the
punctured normalization and `BlockLine.product_limit` the limiting
scalar. `Lift.Comparison.scaled` then continues the coefficient identity
and specializes it on flat sections.

`Operators.stable` cancels the scalar when $\pi_i\simeq\pi_{w i}$.
`Operators.twisted` cancels it under `PinnedPairTransport` and the
matching $\pi_i\simeq\theta\pi_{\operatorname{rev}(w i)}$.
Both conclude `Lift.Evaluations.Equation`, the literal equality
$\Omega_{w,0}\circ R_0=\Omega_0$. The twisted target can have a different
ordered block shape from the source. No final identification of the
inducing representations is included in $R_0$.
