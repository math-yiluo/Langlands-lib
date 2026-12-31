# Passing the signed terminal comparison to a quotient

Let \(q:Z\to X\) be a surjection of the inputs of two pinned cut complexes
for the same twist, commuting with their operators. Fix a support \(B\) of
\(X\), and set \(m=\operatorname{length}(B)-1\). `support_word` constructs
such a support from a surjection of the induction of a cuspidal list. Its
Levi representation is the external tensor product of the chosen
supercuspidal representatives, which is quasicuspidal by `glCuspidalTensor`.

Adjoin the kernel to \(q\). The resulting short exact sequence has finite
length terms, so `InputSequence.ordinary_exact` gives a surjective map
\(q_m\) in degree \(m\). The induced map \(\bar q\) on the cokernels of
the incoming differentials satisfies \(\bar q p_Z=p_X q_m\), where the
\(p\)'s denote the projections. This follows by the definition of
`terminalMap`, including when \(m=0\).

For `comparison_of_quotient`, let \(Y\) be an irreducible ordinary Aubert
image of \(X\) up to sign. The theorem `last_equiv` gives an isomorphism
\(t:\operatorname{last}_m X\to Y\). Suppose an isomorphism
\(e:\operatorname{last}_m Z\to J\) identifies the signed operator on the
quotient with \((-1)^m\beta T\), and every ordinary map from \(J\) to \(Y\)
intertwines \(T\) with \(A\). In particular \(f=t\bar q e^{-1}\) does.
We have \(f e p_Z=t p_X q_m\). Applying this identity on both sides of
the operator comparison and using `degreeMap_op` gives

\[
t p_X U_X q_m=(-1)^m\beta A t p_X q_m .
\]

Lift a nonzero vector of \(Y\) through \(t,p_X,q_m\). The displayed
equality on the lift supplies the nonzero test vector required by
`TerminalComparison`.
