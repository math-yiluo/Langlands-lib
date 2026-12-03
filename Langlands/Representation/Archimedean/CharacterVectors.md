# The subspace of vectors of a character

For an action \(\theta\) of a group \(Z\) on a vector space and a
character \(\chi\) of \(Z\), `characterVectors θ χ` is the subspace
of vectors \(v\) satisfying \(\theta(a)v=\chi(a)v\) for every \(a\in Z\).
An endomorphism that commutes with \(\theta(a)\) for all \(a\) preserves
these equations.

`characterVectorsGroupAction` and `characterVectorsLieAction` use this
preservation to restrict commuting group and Lie algebra actions to the
subspace. The restricted operators have the same values as the ambient
operators after inclusion. In particular these restrictions give the
coefficient actions on prescribed central character spaces of
archimedean modules.
