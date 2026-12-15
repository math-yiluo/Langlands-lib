# A chamber for the split exponent

`ParabolicPair.exists_nonpositive_chamber` chooses a chamber on a fixed split
part for the restriction of a real-linear complex-valued form $f$ on the ambient
algebra. Take the trace dual $H_0$ of the restricted real part. The finite
ambient weight argument of `MinimalParabolicRefinement` gives a regular $H$
retaining all the strict positive weight evaluations at $H_0$. Use $-H$ as
the new regular element. Every positive restricted root $\alpha$ is an ambient
weight and satisfies $\alpha(H)<0$, so $\alpha(H_0)\le 0$. By symmetry of
the trace form this is exactly $\operatorname{Re}f(T)\le 0$ for every trace
dual $T$ of $\alpha$. This allows the real part to lie on chamber walls.

`VoganCharacterData.exists_splitChamber` applies this construction to the pair
in `VoganSplitPair`. Extend the restriction of the given weight to the real
Cartan linearly through the ambient real Lie algebra to the matrix algebra.
Its restriction to the split part gives the required exponent, including the
exponential identity by `character_splitExp`. Existence of root duals follows
from `exists_isTraceDual_of_linearForm`. These are the split exponent and
chamber conditions in `HasThetaStableData`.

`SplitChamber` stores this pair, exponent and their compatibility conditions.
`splitChamber` chooses such a package for use in constructing the inducing data.
