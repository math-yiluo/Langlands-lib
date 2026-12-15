# Trace class from evaluation on joint levels

`kpJointLevelEvaluation` proves `KPJointLevelEvaluationStatement` for positive products of manifold tests. The evaluation hypothesis concerns the original integrated operator $A$ on vectors fixed by each joint level.

## Compression

In `kpEvaluation_compression`, let $P$ be the orthogonal projection onto a subspace with the stated evaluation bound. Evaluation of $jAP$ is represented by $k_x P$, whose squared norm is bounded almost everywhere by $g(x)\|P\|^2$. The dominated evaluation criterion gives a Hilbert–Schmidt operator $jAP$. Postcomposition by $j^*$ recovers $AP$ since $j^*j=1$. The product of its adjoint and itself is trace class and equals $P A^*A P$.

## Joint level

Choose compact open bi-invariance subgroups for the local finite tests. Let $B$ be the ordered product of those tests, $P_U$ the outside projector and $P$ the projection to the joint fixed vectors. Each index occurs in the product. Local left invariance and commutation across distinct places therefore give $P B P_U=B P_U$ by `kpFiniteTests_leftFixed` and `kpFiniteTests_fixed`.

`PositiveOccurrence.positive` applied to each finite translation shows that $N=A^*A$ commutes with the finite action. Hence $N$ commutes with $B$ and preserves the joint fixed vectors. In particular

$$ B N P_U = (P N P) B P_U. $$

The compression result and the ideal property give trace class. The argument does not use a splitting of the archimedean cover.
