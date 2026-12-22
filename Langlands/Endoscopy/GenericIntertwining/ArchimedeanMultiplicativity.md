# Multiplicativity under a refinement of real induction

AGIKMS, arXiv:2410.13504v3, §2.6, pp. 52–53, uses the Casselman subrepresentation theorem and multiplicativity to pass from principal series to general inducing representations. `WeylLift.Projection.reduction` implements a conditional passage for the local coefficient. It allows distinct refinements $A,B$ on the two sides of an outer Weyl step $w$.

The refined operator has target representation obtained by Weyl transport of the refined source. For comparison with the refinement by $B$, `transportTarget` acts on values by a continuous linear equivalence $E$ of the coefficient spaces, using intertwining of the zero Levi actions and equality of the split parameters. This is a change of model for the refined target. The original and refined inducing representations can have different dimensions.

`InducingTests` uses compact averages over $m(k)$ in the target zero Levi and bounded forms $L_i$ on the original inducing Hilbert space. Its `detect` hypothesis compares the inducing Whittaker values on a smooth vector $v$ and an inner target section $f$ when
$$
  \int t_i(k)(E^{-1} f(m(k)))\,d\rho(k)=L_i(v)
$$
for every test $i$. `Lifts` asks that each original source section $F$ admit a refined section $H$ with the inducing Whittaker values equal on all levels and the corresponding compact identities at $w^{-1}m(k)w$. These are conditions on inducing comparisons. Neither uses the Weyl integrals or the local coefficient.

In the proof, `Projection.test` transfers every compact identity to the output sections by the measure preserving quotient map. Evaluation of the original output gives smooth vectors, so `detect` applies to every target level. `RefinedJacquet.compare` identifies the continued Jacquet values separately on source and target. The refined `Reduction.coefficient` then supplies the product of the coefficients in the refined word. Given the scalar equality with $C_i$, this proves the single letter $[i]$ of the original `Reduction`. The construction retains both absolute integral realizations and assumes the scalar weight bound on the refined side.

This argument separates the local coefficient passage from the arithmetic comparison of gamma products. It assumes the refined reduction, the indicated inducing comparisons, quotient and continuation data, and the equality of scalar products. It does not prove the Casselman theorem or an unconditional formula for all inducing representations.
