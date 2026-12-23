# The ordinary global weighted character

`GlobalCharacterStatement` concerns Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, X.4.9, pp. 1200–1201, definition (1).
Fix $\tilde M$, $V$ containing the ramified and archimedean places, and
quasi-automorphic $c^V$. With $\pi_V$ unitary, the definition is
$$
 I^{\tilde G}_{\tilde M}(\pi_V\otimes c^V,f_V)
 = \sum_{\tilde L\supseteq\tilde M}
    \int_{i\mathcal A^*_{\tilde M}/i\mathcal A^*_{\tilde L}}
    r^{\tilde L}_{\tilde M}(c^V_z)\,
    I^{\tilde G}_{\tilde L}
      (\operatorname{ind}^{\tilde L}_{\tilde M}(\pi_V\otimes z),0,0,f_V)\,dz.
$$
`GlobalWeights.ordinary` uses
`Langlands.TraceFormula.TwistedDiscrete.GlobalWeightedCharacter.value`
for this finite sum of integrals. The height and the residual spectral
parameter on $\tilde L$ are both zero. Use one additive Haar measure `μ l`
on each quotient throughout the comparison.

## The scalar factor

`GlobalParameter` records a Frobenius representative outside the finite part
of $V$ and its `QuasiAutomorphic` derivation in the system of adelic models of
X.4.1, p. 1176. `GlobalWeights` supplies coordinates for the real split
component and a weight decomposition as in `UnramifiedGrowth`. For a line
factor `FromParameter` requires the Euler denominators of the indicated
adjoint weight space evaluated at this representative. The residue cardinality
is the absolute ideal norm. `OppositeWeights` carries the two partial
$L$-functions for these polynomials and their conjugates. Their symmetric
derivatives are evaluated after removal of removable singularities as in
`RankOne`. Choosing the weight spaces, the decomposition tree and the two
continuations is part of specifying the input. This statement does not
construct these choices from quasi-automorphy alone.

With the Euclidean identification of the imaginary parameter space with $E$,
`Relative S l` is the orthogonal complement of the split space `S.a l`.
`weight` evaluates the X.4.1 recursion on this subspace. The first conclusion
identifies the full evaluation with its pullback under orthogonal projection
and gives some integer $n$ for which division by $(1+\lVert z\rVert)^n$
gives an absolutely integrable function on the quotient. The hypothesis on
individual symmetric derivatives is `WeightBlock.ScalarBounds` from the
analytic reduction of X.4.1, pp. 1182–1183.

## The semi-global factor

`InducedRow` uses the single-group twisted trace formula inputs of X.4.6 (1),
p. 1197, for each induced twist. Its `J` is the non-invariant character row,
`maps` consists of the Levi maps, and `input` identifies the common orbital
quotient with the top one. `invariant` evaluates `CompactSystem.compactTheta`,
the subtraction recursion on these domains. Unitarity is used in the source
to take the indicated value at zero. Here that single-group row is supplied
at zero and the needed estimate on each test is the explicit `RapidDecay`
hypothesis of the global twisted trace formula. The conclusion gives absolute
convergence before summation and complex linearity on the orbital quotient.
