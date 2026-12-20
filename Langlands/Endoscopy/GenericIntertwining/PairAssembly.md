# The signed product with induced Artin factors

This is the spectral-line calculation for AGIKMS, arXiv:2410.13504v3, Proposition 2.1.7, p. 38, using the maximal steps of §2.2, the decomposition of §2.3 and the classical inversion sets of §2.5. `PairAssembly` fixes the common nonarchimedean character and epsilon system, supplying a `PairExchange` for each increasing block pair and sign, and a `PairMaximal` for each single block. The single blocks share the field of the tensor factor and the residual dimension.

There are two ways to evaluate these data.

* `line` and `grades` retain the induced pairs over the ground field. The ordered `coefficients` use the inverse Weyl constant at each step and the specified graded gamma functions. The slope is $d_i-d_j$ or $d_i+d_j$ for an increasing pair and $d_i$ for a single block.
* `factors` uses the tensor factors over their own fields. For an exchange the Weyl and epsilon factors have a common unit `correction` which cancels. For a single block the extension constant to the power $k n_0$ stays in the tensor epsilon and the full Weyl factor stays in the step, so the extra common unit is one.

`matches_step` and `shahidi_eq` compare these evaluations by separating the two types of root. They use `SignedFactors.exchange` and `SignedFactors.maximal` to read back the corresponding positive data. `coefficients_eq` identifies the ordered lists for the Artin gamma choice before forming any product. `reduction` then constructs the Arthur comparison from a partition of the inversion fields and the factorization of the two Euler values and one epsilon value used by the normalization.

`Transport` requires stability of the pair weights at one for increasing indices with both signs and stability of the products of the two single-block weights. The reversal identity built into `SignedFactors` extends this to all orders of the indices. For a list enumerating the signed inversions without repetition, `extends_one` applies the holomorphic extension and signed cancellation to the ground-field Artin product. It proves the value one along the supplied positive line, without requiring either the individual coefficient or the normalizer to be regular at zero.

The input pairs must be identified with the geometric summands to apply the result to a group, including the conjugate-dual convention for negative blocks. The decomposition, weight transport and inversion enumeration are hypotheses. No assertion about Shahidi gamma factors or the analytic continuation of an intertwining operator is needed for this Artin calculation.
