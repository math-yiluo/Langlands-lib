# The continuous quotient map of a smooth matching problem

This module assembles the comparison with the single-datum conventions in the setting of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.3–8. All maps here use fixed measures. An archimedean `Problem` includes the norm data, factor transformation law and compatible measures. The functions in the auxiliary space transform by the inverse central character.

`SmoothProblem.reps` and `transversals` select finite transversals by `Transfer.Archimedean.matching`. Absolute convergence of the full-centralizer integrals follows from `orbitalIntegrals` on both sides. `SmoothProblem.Data` adds compatible neutral-centralizer measures and components on the source, existence of raw matches for all source tests, density of norm rows and continuity in the regular index of the normalized stable orbital values for each target test. These last requirements remain hypotheses.

`Data.transfer` is the continuous map from the invariant quotient `source` to the stable quotient `target` obtained by `continuousTransferOfRaw`. The discriminant comparison follows from `sameRoots`. In the source coefficients the connected-centralizer normalization is converted by the inverse component index, and the source character enters the twisted orbital integral. The stable side uses the projected discriminant. The precise graph equality in `Data.graph` is
$$
 f\text{ matches }g \quad\Longleftrightarrow\quad
 L([f])=[\lvert d\rvert_F g],
$$
where $d$ is the source twist determinant in the norm data. For the forward direction apply the normalized row comparison and determination by the dense norm rows. For the reverse direction evaluate the quotient equality and use `matches_iff` with the factor law and compatible measures of the problem.

`Data.hasMatch` writes the raw solution in the auxiliary test space used to form the quotient. Applying the graph equality to such a solution shows that the same map satisfies the normalized equations for every choice of source representatives (`isTransfer_for`). `unique` proves uniqueness for each such choice by evaluation on representatives of the source quotient and determination on the target.
