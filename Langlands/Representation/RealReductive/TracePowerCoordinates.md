# Adjoint contraction in adapted coordinates

Let $Y_i$ be an adapted orthonormal basis for the positive trace form
$B$, with involution signs $s_i$. `signedTraceVector Y s a` is
$X=\sum_i s_i a_i Y_i$. This choice identifies the covector with
coordinates $a_i$ with a Lie algebra element via the invariant trace
pairing $\beta$. The signs account for $B(Y_i,Z)=s_i\beta(Y_i,Z)$.

`adjointTraceEnergy_signedTraceVector` computes
\[
 B(\operatorname{Ad}(g)X,\operatorname{Ad}(g)X)
 =\sum_i\left(\sum_j B(Y_j,\operatorname{Ad}(g^{-1})Y_i)a_j\right)^2.
\]
Cyclicity of each regular trace in `involutionInvariantForm` moves the
adjoint action to the other argument with inverse group element. Applying
`involutionTraceForm_eq_mul_invariantForm` to both basis vectors gives the
coordinate relation with the two signs. Expand $X$ and apply Parseval's
identity `sum_lieTraceForm_mul`. The remaining sign squares to one.

At the identity the energy is $\sum_i a_i^2$. If this is one and all
positive powers of $X$ have zero regular trace,
`exists_adjoint_sum_sq_lt_one` gives a group element for which the displayed
sum is strictly less than one. The proof uses
`exists_adjoint_trace_lt_of_regularTrace_pow_eq_zero` and the nonvanishing
of $X$ implied by unit energy.

For evaluating trace powers, `regularMatrix_signedTraceVector` also
expands the entries of the matrix of left multiplication by $X$. Linearity
gives the coefficient $s_i M(Y_i)_{pq}$ of $a_i$ in entry $(p,q)$.
