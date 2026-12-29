# From ordered orbital integrals to the two Levi operators

`Langlands.Endoscopy.Tempered.mixedOrbital` proves
[MixedOrbitalStatement](MixedOrbitalStatement.md). It implements the
product-test comparison for the full GL product, following the method of
[AGIKMS](https://arxiv.org/abs/2410.13504v3), Lemma 6.3.1, pp. 106–107.
The statement specifies the point-index normalization used here and the
GL and residual hypotheses.

## Detection and change of representative

The external GL model is irreducible by the finite tensor product theorem
and admissible Schur for its factors. Apply
`twistedDistribution_linearIndependent_of_iterate` to this one model with
its extension $U$. The assumed period is a period of the GL automorphism.
The twisted distribution $\Phi$ is nonzero, so some test $f$ in the spanning
set satisfies $\Phi(f)\ne 0$. Choose the specified transfer $g$ for this
one $f$ and retain it for every residual test.

The lift fixes $m=(1,\varepsilon^{-1})$. For every class $c$, the
intertwining property thus gives $T_c\pi_c(m)=\pi_c(m)T_c$. Move the left
translation by $m$ through the integrated operator using cyclicity of the
finite-rank trace. This replaces $T_c$ by $\pi_c(m)T_c$ on the original
test. On a product test the translation affects only the residual variable.
The index identity `localIndex` then gives

$$
 \operatorname{pointTrace}(f\otimes h)=C_y\operatorname{trace}(f,h),
$$

with $C_y$ the residual correction. On the target
`LeviIndex.pointTarget_ratio` gives the same factor $C_y$ when the test is
scaled by `LeviIndex.ratio`.

## Joint matching

Define a joint match by undoing the shift on the source and requiring
equality of the iterated orbital distributions with those of a test
representing the given target function. For the product of $g$ with a sum
of connected residual tensors, the function uniquely specifies the target
test. Its support meets the required condition, which persists under scaling.
Scale it by the ratio, apply the assumed point-index identity, then cancel
$C_y$. Evaluation on the tensor sum gives the GL stable value times the
sum of the residual values.

`orderedResidual` provides the residual product character identity, the
matched sums for supported tests and the component property of the source
orbital distributions. The partial evaluations of pure products factor.
Consequently the GL orbital equalities for $f,g$ and the ordered residual
matches give the joint matches. In the even case, a test supported on the
complementary component agrees with zero on every contributing residual
orbit, so the joint target can be taken to be zero.

## Compatibility and the split endpoint

Away from split $O(0)$, apply `mixedNormalization` with the zero matches and
`residualNaturality` with the given residual component. At split $O(0)$,
the degree formula and positivity of the dimensions of the blocks exclude
all block indices. Thus every component vector is zero. Every point is the
identity by `TrivialEndpoint`. The identity permutation and identity linear
equivalences realize the determinant action, and every pairing evaluates
to one. This proves compatibility, naturality and the residual sign condition
directly at the endpoint.

Finally `mixedLeviAction` gives the unrestricted trace and the shifted
operator at each occurrence, using equality of pairings at equal labels.
On pure tensors the action of $\rho_c(\varepsilon^{-1})$ cancels the
residual multiplier. Linearity gives the original operator on the entire
inducing space.
