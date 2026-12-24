# Continuation of the weight on one compact type

`ContinuedWeightStatement` is the finite-dimensional operator version of
the regularization in Arthur, *Canonical normalization of weighted
characters and a transfer conjecture* (1998), §2, Lemma 2.1 and Proposition
2.3, pp. 5–8. The application is the unitary case of Waldspurger, *La
formule des traces locale tordue*, §2.7. Here real coordinates parametrize
imaginary twists, and analyticity refers to real analyticity on this axis.

Take a root set \(R\), Levi space \(a\), and roots \(A\subseteq R\) with
nonzero restriction to \(a\). Assume `IsOppositePair` for the chosen factors
\(r_\alpha,s_\alpha\) on each of these roots. Thus they are meromorphic
on the imaginary axis, with nontrivial forward germ and conjugate values
on punctured imaginary intervals. Take a finite-dimensional complex Hilbert
space \(H\), unitary identifications \(N_S(x):H\to K_S\) satisfying
`RankOneTransitions`, and assume \(x\mapsto N_S(x)z\) analytic for every
vector and every chamber. These are hypotheses on the normalized operators.

Let \(q_\alpha\) be the meromorphically regularized quotient
\(r_\alpha/s_\alpha\) on the imaginary axis (`axisRatio`). For
\(v_\alpha=\operatorname{restrictedRoot}(a,\alpha)\), form the chambers

\[
 D_S(x,\Lambda)=
 \prod_{\alpha\in A\cap S}
 \frac{q_\alpha(i(x+\Lambda/2)(v_\alpha))}{q_\alpha(ix(v_\alpha))}
 \;N_S(x)^{-1}N_S(x+\Lambda).
\]

`continuedWeight` takes the limit of the sum of
\(D_S(x,\Lambda)/\theta_S(\Lambda)\) through the simultaneous nonvanishing
set of the denominators as \(\Lambda\to0\). This limit exists in norm for
every \(x\) and defines an analytic operator \(W(x)\). On `regularAxis`,
where all individual factors are analytic and nonzero, the restored
forward and backward operators of `PairedNormalization` satisfy
`RegularData`, and the original weight formed from them equals \(W(x)\).
The equality concerns the limits and allows the chamber functions to
differ away from zero displacement. This regular set is dense, so the
extension is unique among continuous operator functions. For an analytic
matrix \(B(x)\), the trace of \(W(x)B(x)\) is also analytic. Passage to a
sum over compact types requires additional arguments.
