# Proof of the compact diagonal formula

`InductionTrace.inductionTrace` proves `InductionTrace.Statement`. Fix a
compact picture as in `CentreInduction.NormalizedTrace`, an imaginary
parameter \(\nu\) and an ambient test \(f\). Write \(T\) for the twisted
operator `P.integrated X.D.dg ν f` and \(g\) for a Levi test equal to the
normalized constant term of \(f\). The goal is
\[
 \operatorname{tr}(T)=\tau.\mathrm{traceAt}(e,\nu)(g).
\]

The starting action is Waldspurger, *La formule des traces locale tordue*,
arXiv 1205.1100v2, §2.5 (3), p. 37. Its character factor on the right
variable gives the weight \(\omega(k)\) in the section kernel.
The proof applies `InductionKernel.Statement` to `InductionEntries.Statement`
and `TwistedIwasawa.Statement` to obtain the columns and the formula for
evaluating \(T\).

Choose the Levi tests \(B(x,k)\) and their common compact open level \(J\)
from `InductionEntries.Statement`. Put \(W=P_\nu^J\), which is finite
dimensional by admissibility. Right invariance in \(x\) and the right
translation law put every column in \(W\). They also put the image of
the integrated operator \(T\) in \(W\). For the latter assertion,
evaluate at \(xt\) and \(x\) for \(t\in J\) and use the kernel formula
against each algebraic linear functional. These functionals separate
the values of the section, and the transport \(R_\nu\) is injective.

The open subgroup \(U=K\cap J\) has finite index in \(K\). Choose
representatives \(k_i\) of \(K/U\) and set
\[
 c_i=\int_{k_iU}\omega(k)\,dk .
\]
For every right \(U\)-invariant scalar function \(b\), integrating
\(\omega b\) gives \(\sum_i c_i b(k_i)\). This follows by expanding
the integrand with indicators of the open cosets and integrating the
finite sum. Continuity of the character on the compact group ensures
integrability of each summand.

Let \(p_k\) be the column with codomain restricted to \(W\), and let
\(q_k\) evaluate a transported fixed section at \(k\). Right invariance
in the second variable and the fixed section law allow the coset formula
to be applied in the kernel evaluation. Testing again by all evaluations
and linear functionals gives
\[
 T|_W=\sum_i c_i p_{k_i}q_{k_i}.
\]
Both invariances together yield \(g=\sum_i c_i B(k_i,k_i)\) by the
diagonal constant term formula.

Since \(W\) contains the range of \(T\), `FiniteRankEnd.trace_eq_subspace`
computes the finite-rank trace of \(T\) as the ordinary trace on \(W\).
For each summand the opposite composite
\(q_kp_k\) is the integrated Levi entry at \(B(k,k)\). The trace
identity `FiniteRankEnd.trace_eq_of_factorization` identifies its
finite-rank trace with the ordinary trace of \(p_kq_k\) on \(W\).
By `Spectral.imaginaryTrace_eq_heightMultiply`, the height phase in
the entry gives the imaginary Levi trace at the diagonal test. Thus
\[
 \operatorname{tr}(T)=\sum_i c_i\,\tau.\mathrm{traceAt}(e,\nu)(B(k_i,k_i))
 =\tau.\mathrm{traceAt}(e,\nu)(g)
\]
by linearity.
