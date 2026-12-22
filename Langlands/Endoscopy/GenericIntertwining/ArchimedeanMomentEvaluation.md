# Reconstruction from shifted moments

Fix a determinant shift $\delta$ and its finite-dimensional coefficient space
$E$ as in `ArchimedeanWeylMoment`. The input at parameter $\nu$ belongs to
smooth normalized induction $I_\nu$ from a unitary Hilbert representation.
The target $V$ can be any complex normed space.

`meromorphicEvaluations` uses `entireSaturation` of `extendibleEvaluations`.
A family in this submodule agrees on $U_0$, after multiplication by a single
entire scalar function that is not identically zero, with a family of continuous
linear maps regular on $U$ in the translated and compact tests of
`ArchimedeanRegularEvaluation`. The parameter for the input sections is specified
by a map $p$ and can in particular be $\nu$ or $\nu+\delta$.

`RegularEvaluation.lift` precomposes a regular evaluation on $I_{\nu+\delta}$
with `momentLift` for a fixed $e\in E$. For a translate by $g^{-1}$, conjugating
the lift back by $g$ sends a flat family to a flat family. Indeed on the compact
subgroup the two transport factors in the lift depend only on $-\delta$ and
the input is evaluated at $g(g^{-1}k)=k$. For a compact translate by $k^{-1}$
the conjugated lift has coefficient $e(k^{-1}\,\cdot)$. Its coordinates in a
fixed basis of $E$ vary continuously with $k$. These give the two expansions
used in `RegularEvaluation.precomp`. The same denominator then works for
`lift_mem_meromorphicEvaluations`.

`mem_meromorphicEvaluations_of_moments` applies this to the moments
$L_\nu\circ\mathrm{momentMul}_{\nu,e}$ of a family $L_\nu:I_\nu\to V$.
Choose a basis $e_i$ of $E$ and the coefficients $f_i$ from
`exists_coeff_partition`. The sum of the moments for $e_i$ precomposed with
the lifts for $f_i$ equals $L_\nu$ by `sum_momentMul_momentLift`. Closure
under finite sums gives the conclusion. This argument is a consequence of
the determinant partition and requires meromorphic extendibility of the moments
as a hypothesis.
