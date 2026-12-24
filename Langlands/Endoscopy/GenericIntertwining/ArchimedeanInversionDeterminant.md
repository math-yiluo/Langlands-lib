# Split conjugation on the inversion space

Let \(w\) be a lift from \(P\) to \(Q\). The subspace `w.reverseSpace` of
\(\mathfrak n_Q\) consists of vectors carried into the opposite source
radical by \(\operatorname{Ad}(w^{-1})\).
`det_reverseSpace` computes the determinant of the restriction to this
subspace of conjugation by \(\exp H\), for \(H\) in the target split Lie
algebra. It is

\[
 \exp\bigl(\rho_Q(H)-\rho_P(w^{-1}H)\bigr).
\]

The formula follows from the restricted root decomposition. For each positive
root of \(Q\), `signedPull` transports the root back to \(P\) and negates
it if necessary to make the result positive. The corresponding construction
for the inverse lift undoes this operation. Root transport preserves
multiplicities by the adjoint isomorphism, and sign change preserves them
by the dagger map. Reindexing the source half sum by this bijection and
subtracting it from the target half sum cancels the roots with preserved
sign. Each root with reversed sign contributes its full evaluation times
its multiplicity, as stated in `rho_sub_eq_sum_inversions`.

The sum of the reversed root spaces lies in `w.reverseSpace` and, together
with `w.forwardSpace`, spans the target radical. Disjointness from the
forward space proves equality in `reverseSpace_eq_biSup`. Finally the proof
uses the root basis argument of `ParabolicPair.nilradicalDet_splitPartExp`
on this smaller sum. Conjugation acts on the space of a root \(\beta\)
by \(e^{\beta(H)}\), so the determinant in the collected basis exponentiates
the weighted sum above.
