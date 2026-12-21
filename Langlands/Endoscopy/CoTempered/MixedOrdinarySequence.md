# Exactness on ordinary terminal models of the isolated block

The inclusion used in the family calculation of AGIKMS, Corollary 4.5.3,
needs an embedding for the single mixed block. For this step only the
underlying representations are needed. `InputSequence.terminal_exact`
proves a general fact for a short exact sequence of finite-length smooth
representations of positive-rank general linear groups. If the middle term
has `SupportAt` in degree $k$, the ordinary terminal maps form a short exact
sequence at $k$.

`ordinary` equips the matrix cut complex with the identity operator so that
its differentials and maps can be used in `TraceDiagram`. Exactness of
normalized Jacquet modules and of normalized induction gives exactness for
each cut set. Taking preimages separately in each component gives the same
result for the degree maps. Subquotients inherit the support of the middle
term, so concentration gives exactness below $k$ for all three complexes.
The projection in degree zero is the identity. In positive degree its
kernel is the incoming boundary by the definition of the cokernel.

`TraceDiagram.ChainMap.Exact.induced` now applies. The resulting arrows
agree with `ActualCutComplex.terminalMap` by evaluating both on the
surjective terminal projections. `InputSequence.embedding` transports
the first map to prescribed models using two `DualAt` comparisons. This
step requires no choice of model for the third terminal object.
