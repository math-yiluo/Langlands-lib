# Odd angular weights at the selected real places

For \(e<0\), use the complex coordinate `complexCoordinates e` on
\(\mathbb R[\sqrt e]\). The continuous character `oddAngular e m` sends a
nonzero element with coordinate \(z\) to \((z/|z|)^{2m-1}\) for \(m\in\mathbb Z\).
By `realChi_isChi` the first power restricts to the sign on real scalars.
`oddAngular_isChi` proves that every indicated power has the same restriction,
using that the sign squares to one.

Let \(L=K(\sqrt d)\) be a totally complex quadratic field extension of a
number field \(K\), with distinct selected real places at which \(d\) is
negative. Write \(\sigma_i\) for `quadraticEmbedding r d i`, the embedding
determined by that real coordinate. Suppose a Hecke character \(\xi\) of
\(L\) and an integral infinity type \(t\) satisfy

\[
t(\sigma)+t(\bar\sigma)=1,\qquad
\xi_\infty(x)\prod_{v\mid\infty}|z_v|
 = \prod_{v\mid\infty} z_v^{t(\sigma_v)}
                       \bar z_v^{t(\bar\sigma_v)}
\]

where \(z_v\) is `InfinityType.coordinate v x` for the representative
embedding \(\sigma_v\) of the place. `quadraticReal_eq_oddAngular` proves
that the oriented component `quadraticReal r d ξ i` equals the underlying
homomorphism of `oddAngular (radicands r d i) (t (quadraticEmbedding r d i))`.
In particular `quadraticReal_isChi` supplies the local χ-data condition.

## Derivation

`oddAngular_normalized` uses \(z\bar z=|z|^2\) to identify
\(z^p\bar z^q/|z|\) with \((z/|z|)^{2p-1}\) when \(p+q=1\).
`oddAngular_apply` transports the identity to the real quadratic algebra.
To extract a component, apply the infinity identity to the single-place
inclusion of a diagonal unit. The lemmas `HarrisDatum.norm_coordinate_single`,
`HarrisDatum.toCharacter_single` and `HarrisDatum.infiniteComponent_eq_atInfinity`
give the formula in the representative coordinate. When the representative
is \(\bar\sigma_i\), conjugating the coordinate interchanges the two powers,
leaving the formula at \(\sigma_i\) unchanged.

`dense_quadraticEmbedding` uses density in the completion, surjectivity of its
complex embedding and, when needed, complex conjugation. Restricting to
units by openness and applying the inverse complex coordinate gives
`dense_extendUnit`. Finally `quadraticReal_apply` and continuity from
`smoothQuadraticReal` extend equality on those diagonal units to the entire
local group. This computation only assumes the displayed infinity identity
and purity, independently of how the global character is constructed.
