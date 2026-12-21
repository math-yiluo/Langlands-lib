# Independence of summable ordinary character expansions

Arthur, *A stable trace formula III*, §9, pp. 131–132, combines (9.1) with
*I*, §3, (3.6), p. 40, and §7, Lemma 7.3(a), p. 101. The resulting sum of
ordinary characters vanishes on adelic tests. To compare the coefficients
one needs independence for the sums that occur there. The criterion below
is a Hilbert space argument for this step, derived from the positive
operator associated to a convolution square. It allows infinite support.

## Test criterion

Let $H$ be the group on which the compactly supported lifts of the tests
are evaluated, with integration measure $\mu$. For each class $i$ of a set
$s$ of `UnitaryClass` put $A_i(f)=\int_H f(x)\pi_i(x)\,d\mu(x)$, using the
irreducible copy in the chosen representative of the class. The character
is the operator trace of $A_i(f)$. `hilbertAction` gives that same action as
a `HilbertRepresentation`. Its irreducibility follows by restriction.
A continuous linear equivalence of two of these actions yields a unitary
one by the intertwiner form of Schur's lemma, so the classes distinguish
the actions up to continuous linear equivalence.

`HasTranslatedSquares μ s U` requires that for each $k\in s$ one can find
$f$ with $A_k(f)\ne 0$ such that for every $g\in H$ a single test $h\in U$
realizes the trace-class operators

$$
 A_i(h)= A_i(f)^* \pi_i(g) A_i(f) \qquad (i\in s).
$$

This is the operator identity suggested by $f^* \ast \delta_g \ast f$. By specifying
the operator identity directly, the criterion uses the measure of the
integrated action throughout. There is no additional volume factor.
`HasTranslatedSquares.independentOn` gives `IndependentOn` for the ordinary
characters on $U$. In particular `coeff_eq_of_independentOn` applies to
two pointwise summable expansions agreeing on these tests.

## Proof

Fix $k$ and $f$ as above and put $A_i=A_i(f)$. For each $i$ choose an
orthonormal Hilbert basis $(e_{ij})_j$. The trace formula in a basis gives
$\operatorname{tr}(A_i^* A_i)=\sum_j\|A_i e_{ij}\|^2$. In particular this
trace is nonzero for $i=k$, since the basis expansion of each vector would
otherwise give $A_k=0$.

Suppose that $\sum_i c_i\operatorname{tr}(A_i(h))$ is summable and zero on
$U$. Choose $r_i^2=c_i$. The vectors $r_i A_i e_{ij}$ and
$\overline{r_i} A_i e_{ij}$ each form a square-summable family over all
$(i,j)$, by absolute convergence for the test at $g=1$. Their matrix
coefficients at $g$ sum to zero by the trace formula for the test at $g$,
with the inner product linear in its second entry.
`HilbertRepresentation.tsum_matrixCoefficient_block_eq_zero` separates
the copies with $i=k$. At $g=1$ this gives
$c_k\operatorname{tr}(A_k^* A_k)=0$. This proves the assertion for $k$.
`translatedSquares_eq_zero` implements this argument for Hilbert actions.

For a central subgroup $Z$ and fixed character $\chi$,
`HasTranslatedSquares.independentOn_of_lifts` uses
`UnitaryClass.character_eq_of_project_eq`. Under the stated compatibility
of the group, subgroup and quotient measures, a lift from any test family
covering the same central projections gives the same values on all classes
with character $\chi$. The projection here integrates $\chi(z) f(zx)$
against the subgroup measure.

The criterion leaves the existence of the translated squares and their
traceability on the intended adelic tests as hypotheses. It concerns the
ordinary character sum in part (a). The stable character comparison on the
unstable subspace in part (b) requires a separate argument. No induction
hypothesis or stabilization identity is used here.
