# Characteristic differential equations on the weighted cutoff

`unitaryWeightedCutoffTrace` evaluates the chamber cutoff transform at
the negative-trace covector of the imaginary diagonal with real coordinates
\(\eta\) and multiplies it by `unitaryLieVandermonde`, the product of
\(\mathrm{i}(\eta_{i,k}-\eta_{i,l})\) over all factors \(i\) and pairs \(k<l\).

Both `contDiffAt_unitaryWeightedCutoffTrace` and
`eval_unitaryWeightedCutoffTrace_cartanCoeff_eq_zero` require a source angle
\(\theta\) in `unitaryLieAngleChamber w ∩ unitaryLiePositiveAngles p`.
At an evaluation angle \(\eta\) whose negative-trace covector belongs to
`unitaryLiePositiveDualCone`, the weighted cutoff is smooth. If the real
coordinates of \(\eta\) are pairwise distinct within each factor, the
constant-coefficient differential operator of each nonleading characteristic
coefficient of each factor vanishes on the weighted cutoff at \(\eta\).
The latter theorem expresses this pointwise equation by evaluation of a smooth germ.

The proof iterates the two intertwining identities for
`unitaryWeightedCartanGerm`. Multiplying by the ambient coefficient or
applying the ambient trace Laplacian preserves both smoothness on the
open set and conjugation invariance. Induction therefore transfers
each commutator on the germ of the cutoff. The order-\(d\) commutator for
a degree-\(d\) coefficient on the Cartan is \(2^d d!\) times its
constant-coefficient differential operator. The ambient commutator
vanishes at the diagonal parameter by
`eval_unitaryLieCharpolyCommutator_cutoffTrace_eq_zero`. Evaluating the
transferred germ and canceling \(2^d d!\) gives the equation.
