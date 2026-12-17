# Normalizing Haar measure in Galois-fixed coordinates

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.7, p. 16,
the Haar measure on the acting group gives the integral subgroup mass
one. The construction here realizes that normalization on the fixed group
of coefficient points, where the rational classes in a stable orbit are
defined.

Let \(k\) be a nonarchimedean local field, \(G/k\) an affine group
scheme with an [integral model](../IntegralModel.md) `M`, and \(L/k\)
a Galois extension with a topology inducing the given one on \(k\).
Under the [homeomorphism](../Rational/FixedTopology.md)

\[
 e\colon G(k)\longrightarrow G(L)^{\operatorname{Gal}(L/k)},
\]

`fixedIntegral` is the inverse image of `M.integralPoints` by \(e^{-1}\).
It is an open subgroup by continuity and openness of the integral-point
image on \(G(k)\). The lemma `mem_fixedIntegral` tests membership on
extended points. Compactness follows by the homeomorphism from compactness
of the original subgroup. The identity lies in its interior, so
`fixedIntegralCompact` gives a compact set with nonempty interior.

If \(L\) is a topological ring, the fixed subgroup is a topological group.
`fixedHaar` applies `Measure.haarMeasure` to the compact set just obtained,
using the Borel measurable space. `fixedHaar_self` proves the required
normalization. For \(G\) locally of finite type `fixedHaar_eq_iff` shows
that any left Haar measure on this group is equal to `fixedHaar` precisely
when it gives `fixedIntegral` mass one. Indeed, a countable base transfers
from the rational points by \(e\), and the positive compact set gives
local compactness. The resulting sigma-finiteness allows the normalized
Haar uniqueness theorem to apply. No right invariance is asserted.
