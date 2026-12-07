# The Kazhdan–Patterson cover is a finite central covering

The module `Langlands.Covering.KazhdanPatterson.KPCoverFiniteCentralCovering` proves that the
adelic Kazhdan–Patterson cover, with its quotient topology, is a finite central covering of the
adelic points of the group scheme `GL_r` in the sense of
`Langlands.Covering.CentralCover.IsFiniteCentralCovering`. All declarations are in the namespace
`Langlands.KazhdanPatterson`.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  registered as `kazhdan-patterson-1984-metaplectic-forms` (PDF page = printed page − 33): §II.1,
  printed p.107. There the map `G̃_𝔸 → G_𝔸` is a finite covering map, and the usual consequences of
  reduction theory hold for the discrete subgroup `G_k`.
- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*, Cambridge
  University Press, 1995, registered as `moeglin-waldspurger-1995-hypotheses-notation`: I.1.1,
  printed p.2. A finite central covering of `G(𝔸)` is a topological group with a surjective
  morphism of topological groups onto `G(𝔸)` whose kernel is a finite subgroup of the centre and
  which is a topological covering.

The predicate `IsFiniteCentralCovering π` of the Library has four fields: `π` is surjective, `π`
is a covering map (`IsCoveringMap`), the kernel of `π` is a finite set, and the kernel lies in the
center of `E`.

## Setting

The data are those of the module `Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance`:
a number field `K`, `n` with `NeZero n`, `r`, a commutative coefficient group `A` and an adelic
cocycle datum
`D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) r) A`.
The projection `kpCoverProjection D` is the projection `kpNumberFieldAdelicProjection D` of the
cover onto `AdelicGL K r`, followed by the inverse of `GeneralLinearGroupPoints.adelicEquiv K r`.
The topological statements use the topology `D.adelicTopology` on the cover and assume, as the
statements of `KPCoverEisensteinInstance` do:

- each local cover `(D.localCocycle v).Extension` is a topological group;
- `hOpen`: at almost every place the lifted level `D.liftedLevel v` is open;
- `hπ`: each local projection `NormalizedTwoCocycle.Extension.projection (D.localCocycle v)` is a
  local homeomorphism.

The Kazhdan–Patterson cover `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs`
has `A = rootsOfUnity n K`, which is finite. So the main theorem applies to it.

## Results

- `kpCoverProjection_apply`: the defining formula of `kpCoverProjection D`.
- `kpCoverProjection_surjective`: the projection is surjective. This is the surjectivity
  `kpNumberFieldAdelicProjection_surjective` followed by the bijection `adelicEquiv`.
- `kpCoverProjection_eq_one_iff`: `kpCoverProjection D x = 1` exactly when `x` is the coefficient
  `inl D.cocycle x.left`. This is `kpNumberFieldAdelicProjection_eq_one_iff`, since `adelicEquiv`
  is injective.
- `ker_kpCoverProjection_subset_range`: the kernel is contained in the range of `inl D.cocycle`.
- `kpCoverKernelCoefficient`: the coefficient inclusion `inl D.cocycle : A →* D.cocycle.Extension`,
  as a homomorphism into the kernel of `kpCoverProjection D`, with `kpCoverKernelCoefficient_apply`.
  It is injective (`kpCoverKernelCoefficient_injective`, by the component `left`) and surjective
  (`kpCoverKernelCoefficient_surjective`, by `kpCoverProjection_eq_one_iff`), so the kernel of the
  projection is a copy of `A`.
- `ker_kpCoverProjection_le_center`: the kernel lies in the center of the cover, because the
  coefficients are central (`CentralTwoCocycle.inl_mem_center`).
- `ker_kpCoverProjection_finite`: for finite `A` the kernel is finite, being contained in the
  range of `inl D.cocycle`.
- `kpCoverProjection_isLocalHomeomorph`: under the topological hypotheses the projection is a
  local homeomorphism. It is the composite of the local homeomorphism
  `kpNumberFieldAdelicProjection_isLocalHomeomorph` with the homeomorphism inverse to
  `GeneralLinearGroupPoints.adelicHomeomorph K r`, whose underlying equivalence is `adelicEquiv`.
- `kpCoverProjection_isCoveringMap`: under the same hypotheses the projection is a covering map.
- `isFiniteCentralCovering_kpCoverProjection`: for finite `A` and under the same hypotheses,
  `IsFiniteCentralCovering (kpCoverProjection D)` holds for the topology `D.adelicTopology`.

## Proof of the covering property

The cover is a topological group by `RestrictedProductCocycleData.adelic_isTopologicalGroup`
(which uses `hOpen`). The projection is a local homeomorphism, so it is continuous and open. Being
also surjective, it is a quotient map. Its kernel is the fibre over the identity. The image of
the kernel is a single point, which is a discrete set, so the kernel is discrete
(`IsLocalHomeomorphOn.isDiscrete_of_image`). A homomorphism of topological groups that is a
quotient map with discrete kernel is a quotient covering map by its kernel
(`Topology.IsQuotientMap.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom` of Mathlib), hence a
covering map.
