# The comparison with translated source

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, Theorem 1.8.1(1) (p. 27) and §2.1
(pp. 36–38), use the translated Whittaker functional in the even orthogonal
case of determinant minus one. `ClassicalTable.exceptional` gives the
conditional nonarchimedean specialization in this form. The proof works
for a conjugator $\epsilon$ taking the initial parabolic $D$ to $F$ and
any lift $w$ from $D$ to itself. It uses the signed spectral calculation of
§§2.2–2.3, 2.5 (pp. 39–42, 44–47) under explicit stability assumptions.

Use `Conjugator.residual` for $w\epsilon^{-1}$ from $F$ to $D$. Its input
representation is $\epsilon\pi_z$. A residual operator $B$ gives
`translate` on the original model by composing with $L(\epsilon)$ and the
alignment of the two target representations. `Conjugator.target` places a
functional on the final model for $w\pi_z$ by the inverse alignment.
`target_translate` cancels these alignments in the evaluation. At absolute
convergence `Conjugator.realizes_translate` gives the unnormalized integral
for $w$ with the transported quotient measure.

`Conjugator.comparison` transfers a comparison of two residual families
$J_z,R_z$. The local coefficient equation is applied to $L(\epsilon) f$.
Since $\epsilon\in K$, the translates of a flat family are flat on $K$,
so both meromorphicity on $J_z$ and continuity at zero on $R_z$ transfer.
Linearity of the target alignment transports the normalization germ.
`ClassicalTable.comparison` gives the residual comparison from a reduction
with the ordered coefficients and the indicated normalization. Finally
`Lift.Comparison.exceptional` uses continuation of the source integral on
$F$ and the signed product limit to give
\[
 \Omega_w(0)\circ\operatorname{translate}(R_0)
   = \Omega_{\epsilon}(0)\circ L(\epsilon)
\]
on all sections of the original induced space.

The hypotheses include the analytic evaluations, normalization germ,
reduction for the residual operator, signed inversion enumeration and
stability of the weights. They do not assume a normalized Whittaker
identity. The normalized operator here is constructed by translation.
Identification with independently constructed normalized values and
verification of the hypotheses for a given group are separate issues.
