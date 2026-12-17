# Regularity on a single root hyperplane

`Langlands.Ngo.Cameral.Wall.exists_regular` gives a Lie algebra calculation
for the codimension-one argument in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §2.4. It applies over every extension field \(K\) of the
ground field. If the roots vanishing at a toral vector \(h\) are precisely
\(\alpha,-\alpha\), a single choice of additive root parametrization for
\(\alpha\) gives a regular vector \(h+E\), where \(E\) is the tangent of
that parametrization extended to \(K\).

The calculation derives this local assertion from the linked root
parametrizations `SplitPinning.hasRootRankOneRelations` and the stabilizer
dimension criteria for `lieRegular`. `LinkedRoots.tangent_mem` and
`LinkedRoots.bracket_eq` give vectors \(E,F\) of weights \(\alpha,-\alpha\)
with \([E,F]=H=d\alpha^\vee(1)\). The character differential of \(\alpha\)
at \(H\) is \(2\), nonzero by `GoodCharacteristic.two_ne_zero`. Thus \(H\)
is nonzero over \(K\) since the inclusion is injective on Lie algebras.
`bracket_extend` extends the action of the toral Lie algebra on weight vectors
by linearity in the toral vector, using `Lie.kernelScalarExtension`.

Write \(D=\mathrm{ad}(h+E)\) and \(V=\mathrm{Lie}(T)_K\) inside
\(\mathrm{Lie}(G)_K\). Then \(D(F)=H\) and \(D(H)=-2E\).
`span_top` proves that \(U=\mathrm{im}(D)+V+KF\) is the whole Lie algebra.
The zero weight lies in \(V\) by the self-centralizer theorem, and \(E,F\)
span their root spaces by `finrank_pinnedRootWeightSpace`. If some
ground-field weight vector has extension outside \(U\), choose such a
vector \(v\) of weight \(\beta\) maximizing the integral pairing with
\(\alpha^\vee\). The bracket \([E,v]\) has weight \(\alpha+\beta\), whose
pairing is larger by two. Hence its extension belongs to \(U\). Subtract it
from \(D(v)\) to get \(d\beta(h)v\) in \(U\). This contradicts the choice
of \(v\), since \(d\beta(h)\ne 0\). The weight decomposition followed by
scalar extension proves the spanning claim.

Finally \(H\) belongs to \(\mathrm{im}(D)\cap V\). The dimension formula
for sums of subspaces and rank-nullity give
\(\dim\ker D\leq \dim V=\mathrm{rank}_{\mathbb Z} X^*(T)\), retaining the
central directions. `mem_lieRegular_of_ker_ad` converts this bound into
regularity using the lower bound from `Chevalley.dominance`.
