# Galois transport for the pinned principal slice

Let $M/F$ be affine and locally of finite type, $K/F$ a field extension
and $P$ a `GaloisPinningData` with split pinning $p$ on $M_K$.
For $\sigma\in\operatorname{Aut}_F K$, `KostantGalois.PreservesPinning σ P`
requires that the ordinary action carries the base to itself and sends
each pinned root vector to the pinned vector for the image simple root.
The torus and its inclusion are defined over $F$ as part of $P$.
This condition expresses the pinning compatibility used in twisting the
Kostant construction in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §§1.2–1.3, in particular §1.3.3. The following transport calculations
are derived for the scheme pullback model of the split group.

* `point` applies $\sigma$ to the coefficients of an $M(K)$ point via the
  pullback comparison. `adjoint_point` intertwines this with the semilinear
  Lie action by naturality of conjugation. `point_mem` compares it to the
  transport of a subgroup functor using the twisted $K$-algebra test.
* `positive` and `negative` give equality of the corresponding unipotent
  subgroup functors after transport. The pairings against the translated
  cocharacter are the pairings against the original cocharacter with roots
  permuted. The base condition preserves positivity, and no root pairing
  with the chosen positive cocharacter vanishes. Thus for each sign the
  two inclusions follow from the criterion by signs of relative roots.
* With the original torus affine, `tangent_character` evaluates the
  transported character on a transported tangent point. The test map on
  dual numbers applies $\sigma$ to both coefficients, so the infinitesimal
  coefficient is $\sigma$ of the original one. `toralVector_tangent`
  commutes this action with the differential of the inclusion.
* The pinned sum $x_+$ is fixed by reindexing the simple roots. Pairing a
  character with the sum of positive coroots is invariant under the action
  on characters, by reindexing the positive roots. The character formula
  and injectivity of toral coordinates now give invariance of the Cartan
  element $H$ of the principal triple. In `Ngo.GoodCharacteristic`
  (characteristic zero or greater than twice `Ngo.coxeterBound`), the
  transported lowering element still satisfies the principal triple
  equations with the same $H$ and $x_+$, including the convention for
  tori. Uniqueness gives `minus_fixed`. Finally `slice` uses preservation
  of the bracket to transport the equation $[x_+,Y-x_-]=0$ over $K$.
