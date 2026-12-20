# Left translation and the Weyl integral

The determinant-minus-one calculation in AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §2.1 (pp. 36–38, proof of the local coefficient lemma),
uses the unnormalized identity
\[
  J_P(w,\pi) = J_{\epsilon P\epsilon^{-1}}(w\epsilon^{-1},\epsilon\pi)
               \circ L(\epsilon).
\]
Here the residual operator on the right has the original target parabolic.
Theorem 1.8.1(1) (p. 27) specifies the direction of $L(\epsilon)$.
`Conjugator.eq_translate` derives this identity in nonarchimedean induced
models. The argument applies to every conjugator of parabolic decompositions
and allows any target parabolic.

Let $D,F,E$ be the initial, translated and final parabolics. `residual` has
representative $w\epsilon^{-1}$ from $F$ to $E$. Its product with $\epsilon$
has central discrepancy one (`factor`). Thus the target alignment in
`translate` leaves the value of a section at every point unchanged
(`translate_eval`). Translation on the source evaluates $f$ at
$\epsilon^{-1}g$. In particular, if $\epsilon\in K$, it takes a family
constant on $K$ to another such family (`flat`).

The radical of $F$ is $\epsilon N_D\epsilon^{-1}$. Its image by the
residual representative equals $wN_Dw^{-1}$ (`moved`). This gives a
homeomorphism `quotient` of the left quotients of $N_E$ acting as the
identity on representatives. In `realizes_translate` pull the descended
integrand back by the inverse homeomorphism. On a representative $y$ the
argument is $\epsilon^{-1}(w\epsilon^{-1})^{-1}yg=w^{-1}yg$. The smooth
weak integral transports by the quotient homeomorphism and the change of
Levi by the continuous group equivalence. This proves the integral formula
for the translated operator with the pushforward measure. If a second
measure is specified, `eq_translate` assumes the quotient homeomorphism
preserves these measures. For smooth inducing action and closed source
Levi, uniqueness of the representing vector of the integral then gives
equality with any operator realizing that formula.

These assertions concern the domain of convergence. No factor in the
normalization or meromorphic continuation is identified by this argument.
