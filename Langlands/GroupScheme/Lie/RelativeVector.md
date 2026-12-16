# The relative Lie functor and its local representability

Let `G` be a group scheme over a scheme `S`. For each scheme `T` over `S`,
`infinitesimal T` is the absolute product of its underlying scheme with
`dualSpec`, the spectrum of the dual numbers over the integers. Its structure
map to `S` factors through `T` by the first projection `infinitesimalProj`.
The lift of the integers to the universe of `S` keeps the product in that
universe. `infinitesimalZero` sets ε to zero and `infinitesimalMap` takes the
product of a test morphism with the identity on `dualSpec`.

`relativeKernel G T` consists of actual maps `T[ε] → G` over `S` that restrict
to the group identity along `T → T[ε]`. A `RelativeVector G` consists of an
object `X` of `Over S` affine over the base, natural equivalences from its
points to this kernel, and a left action of `G` on `X` in the sense of
`SchemeAction`. On each test scheme, the action is conjugation in `G(T[ε])`
by the pullback of the acting point along the projection to `T`.

`RelativeVectorGluingStatement` asserts that such an object exists if it
exists for each base change to a member of an open cover of `S` indexed in
the same universe. It requires no common trivialization or transition maps.
The identity kernel is intrinsic, so the local representations can be
compared through their common functor. Affineness here concerns `X → S`.
The statement imposes no smoothness or affineness hypothesis on `G` beyond
the explicit local representability premise. This file states the gluing
result and supplies the definitions.

## Origin

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS 111 (2010), §1.1 pp. 8–9, §1.3.3 p. 11 and §2.1 p. 29, uses the adjoint
action, the Lie scheme of a quasi-split form over a base, and its stabilizer.
The registered published edition is `ngo-2010-fundamental-lemma-published`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
The arbitrary-base functor and the gluing statement are derived here. They
extend the kernel convention in `Langlands.GroupScheme.Lie.DualNumberKernel`
using the product description of the split thickening. On a spectrum the
relevant tensor product is the dual-number algebra, as in
`Langlands.AlgebraicGeometry.Picard.DualNumberBaseChange`. The gluing
criterion specializes Zariski-local representability to that functor. The
paper's hypotheses for invariant theory and regular centralizers play no
role in this representability criterion.
