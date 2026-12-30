# Diagonalization after the change of parabolic

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.2.4, pp. 329–330, the components in (4) are transported to
the model at $P$ by applying $A^{-j}$ to the values and then the normalized
intertwining operator from $\operatorname{ad}_\gamma^{-j}(P)$ to $P$.
`ConjugateCoordinatesStatement` gives the operator calculation behind
(3) under explicit assumptions on the inducing models.

`ParabolicModels` indexes representations by parabolics. The transition
$R_{P|Q}$ is a linear isomorphism intertwining the group actions and
the transitions compose by the cocycle law. The permutation $\gamma$
acts on the indices. The map $C_P$ to the model at $\gamma P$ describes
the first two operations on p. 329, including the scalar from the modulus.
The assumed covariance is $C_P R_{P|Q}=R_{\gamma P|\gamma Q}C_Q$.

In `ConjugateCharts`, the base model is identified by $e$ with $X$,
with twisted operator given by $R_{P|\gamma P}C_P$ there. The equivariant
coordinates $E$ of the ambient model $Y$ include the changes by $A^{-j}$.
Their parabolics $P_j$ can repeat. The ambient twisted action at the
base point factors as $ac$. Projections $p_j$ after the preliminary
operator $c$ give $C_{P_j}E_j$. The ambient last factor $a$ and
$R_{P_j|\gamma P_j}$ have the paired factorizations of
`RankOne.NormalizedPath` from $p_j$ to $E_j$. This requires the comparisons
on open sets and the normalized limits described in `NormalizedEvaluation`.

The conclusion gives the linear equivalence with components
$F_j=e R_{P|P_j} E_j$, its equivariance and the diagonal action of the
twisted operator of $X$. It also gives `Copies` with multiplicity equal to
the cardinality of the finite coordinate set. The lemma leaves construction
of the inducing models, the preliminary coordinates and the normalization
data as hypotheses.
