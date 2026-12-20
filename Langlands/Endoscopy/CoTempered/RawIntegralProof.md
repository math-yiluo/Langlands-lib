# Restriction of the convergent Weyl integral to the maximal induction

`Langlands.Endoscopy.CoTempered.MainDiagram.rawIntegral` proves
`RawIntegralStatement`. For the common lift $w$ and matching quotient measures
of that statement, the unnormalized operators satisfy
\[
  J_0(i_{\mathrm{left}}f)=i_{\mathrm{right}}(Jf)
\]
for every section $f$ of the maximal induction. Both operators are assumed
to realize the convergent integrals in the sense of `Lift.Realizes`.

This is the integral comparison underlying Step 3 of AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
Theorem 6.5.1, pp. 115–116 (arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The quotient homeomorphism and the two evaluations at the identity on p. 116
enter as hypotheses. The normalizing factors and meromorphic continuation
in that diagram lie outside this comparison.

## Pulling the integrals back to the same radical

Fix $f$ and $z\in G$. Write $P=MN$ for the maximal parabolic and $P_0=M_0N_0$
for the refinement. Put
\[
  x(n)=f(w^{-1}nz),\qquad v=(Jf)(z),\qquad T(b)=j(b)(1).
\]
The quotient map $q$ on $N$ and its composite with the comparison map $e$
are measure preserving. For $n\in N$, its image in $N_0$ is an allowed
representative for $e(q(n))$ because $nn^{-1}=1\in M\cap N_0$.
Pullback of the two weak integral formulas therefore gives $v$ as a weak
integral of $x$ and $(J_0(i_{\mathrm{left}}f))(z)$ as a weak integral of
$T\circ x$, both with respect to Haar measure on $N$. The second identification
uses `left_eval`.

For each smooth dual test $\ell$ on the fine inducing representation,
the second formula gives absolute integrability of $\ell\circ T\circ x$.
The linear functional $\Lambda=\ell\circ T$ need not be a smooth test for
$M$. The proof of `outer_linear` justifies testing the first integral by
any linear functional with integrable scalar integrand.

## A compact symmetry of the maximal integral

Choose a compact open subgroup $K$ of $M$ fixing $v$ such that
$z^{-1}wKw^{-1}z$ fixes $f$ under right translation. This is possible by
smoothness and compact-open cofinality in the closed Levi. Put
$a_k=wkw^{-1}$ and let $k$ act on $N$ by conjugation by $a_k$.
The half modulus is trivial on $K$ and on its compact image under
$k\mapsto a_k$. On the image, `HaarModulus.halfCharacter_ker` gives
triviality of the full modulus, so `normalizerCharacter_smul_map` gives
preservation of Haar measure. On $K$, normalized covariance and right
invariance give
\[
  \pi(k)x(n)=f(kw^{-1}nz)
  =f\bigl(w^{-1}(a_k n a_k^{-1})z\,(z^{-1}a_k z)\bigr)
  =x(a_k n a_k^{-1}).
\]

The function $x$ is locally constant. The closed radical is locally compact,
second countable and totally disconnected, so the continuous action admits
an increasing exhaustion by $K$-stable compact open sets. On each such set
the algebraic integral of $x$ is fixed by $K$. Composing $\Lambda$ with the
averaging projector gives a smooth test agreeing with $\Lambda$ on these
truncated integrals and on $v$. Passing to the limit gives
$\int_N\Lambda(x(n))\,dn=\Lambda(v)$. This is the argument of
`SmoothWeakIntegral.HasIntegral.linear_eq_integral` applied to that exhaustion.

Thus $T(v)$ represents the same weak integral of $T\circ x$ as the fine
operator value. `HasIntegral.unique` applies by smoothness and compact-open
cofinality in $M_0$. Finally `right_eval` identifies $T(v)$ with
$(i_{\mathrm{right}}(Jf))(z)$, giving equality of the sections.
