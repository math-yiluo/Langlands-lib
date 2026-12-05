# Inclusion of a coefficient character over compact open levels

Let \(P\) be a complex Harish-Chandra pair and let \(V\) carry both the
actions used by \(P\) and a commuting action of a group \(G\). Suppose
\(E_\chi\) is the character subspace of a coefficient module \(E\) for
a subgroup acting by operators that commute with its coefficient actions.
Then `levelTensorCohomologyCharacterInclusion` is a natural transformation
of presheaves on compact open subgroups of \(G\), with component
\[
H^q_P(V^U\otimes E_\chi)\longrightarrow H^q_P(V^U\otimes E)
\]
induced by the coefficient inclusion \(E_\chi\to E\).

On a pure tensor, the maps in the naturality square apply
`fixedLevelTranslate` to the first factor and the coefficient inclusion
to the second. They commute, so `cohomologyMap_comp` gives naturality on
cohomology. This is the level-wise form of `tensorCharacterInclusion`
from `RelativeCohomologyCharacter` with the transition maps of
`LevelRelativeCohomologyPresheaf`.
