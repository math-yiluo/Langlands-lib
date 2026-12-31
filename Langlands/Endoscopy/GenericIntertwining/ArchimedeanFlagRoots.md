# Restricted roots of complete linear flags

This calculation supplies the type A root geometry for the split archimedean reduction of AGIKMS, Theorem 1.8.1 and §§2.1–2.3. For `FlagPair R completeLabel`, the split part is diagonal because the labels are injective. Assuming that the involution is conjugate transpose, its diagonal entries are real. `entryWeight i j` takes the real part of the difference of the diagonal entries at $i$ and $j$.

`commutator_entry` computes the adjoint Lie action on each matrix entry. A nonzero entry in a root vector therefore identifies its root. If the Lie algebra contains all matrices, the matrix units realize all the weights. Evaluating at the regular diagonal gives the label at $j$ minus the label at $i$. This proves that the distinct pairs are roots and that their positivity is $i<j$.

`simple_entryWeight` shows that a simple restricted root must come from consecutive indices, since any intervening index splits the difference as a sum of two positive roots. `entryRay_trans` proves transitivity of the order read in any chamber. Its defining functional is positive on the two given weights, hence on their sum. This sum comes from distinct indices, and the positive normalization of its root ray preserves the sign.
