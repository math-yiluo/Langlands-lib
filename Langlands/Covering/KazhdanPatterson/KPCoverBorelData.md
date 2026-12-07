# Borel data of the Kazhdan–Patterson cover

The module `Langlands.Covering.KazhdanPatterson.KPCoverBorelData` records facts about the standard
Borel subgroup of the group scheme `GL_r` and its unipotent radical that the covering statements
of `Langlands.Covering.CentralCoverEisensteinStatements` ask for, for the adelic cover of
Kazhdan–Patterson. Its main result is that the canonical lift of the adelic unipotent radical of
the Borel subgroup to the cover is a unipotent lift in the sense of
`Langlands.Covering.CentralCover.IsUnipotentLift`. All declarations are in the namespace
`Langlands.KazhdanPatterson`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*, Cambridge
  University Press, 1995, registered as `moeglin-waldspurger-1995-hypotheses-notation`: I.1.3 (3),
  printed pp.3–4. The adelic points `U(𝔸)` of the unipotent radical of a parabolic subgroup lift
  to the covering, continuously and homomorphically, compatibly with the lift of `G(k)` on `U(k)`.
- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  registered as `kazhdan-patterson-1984-metaplectic-forms` (PDF page = printed page − 33): §II.1,
  printed p.108. There the sections `f ∈ 𝓕₀(ω)` transform on the left under the lift `N*_𝔸` of
  the adelic unipotent radical of the Borel subgroup to the cover, and `K_{𝔸,∞}` is the
  archimedean part of the standard maximal compact subgroup `K_𝔸` of `GL_r(𝔸)`.

The Library predicate `IsUnipotentLift π σ N jN` has three fields: `jN : N →* E` is continuous,
it lies over the inclusion of `N` (`π (jN u) = u`), and it agrees with the rational lift `σ` on the
rational points of `N`.

## Setting

The Borel subgroup is the block parabolic subgroup of the block shape `BlockShape.singletons r`
`(1, …, 1)`, with weight `blockShapeWeight (BlockShape.singletons r)`. Its parabolic morphism is
`blockParabolicHom (Fin r) 𝕜 wt` and the inclusion of its unipotent radical is
`AdelicBlockEisensteinGeometry.blockUnipotentInclusion K (BlockShape.singletons r)`. The subgroup
of the adelic points of `GL_r` studied here is the image `parabolicUnipotentImage K pB iUB` of the
adelic points of the unipotent radical.

The cover data are those of `Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance`: a
number field `K`, `n` with `NeZero n`, `r`, a commutative coefficient group `A` with `a ^ n = 1`
for all `a` (`hA`), and an adelic cocycle datum
`D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) r) A`.
The main theorem uses, as the statements of `KPCoverEisensteinInstance` do, the topology
`D.adelicTopology` on the cover, topological local covers, `hOpen` (the lifted levels are open at
almost every place), `hπ` (each local projection is a local homeomorphism), and a lift
`σ : RationalGL K r →* D.cocycle.Extension` of the rational points with
`hσ : ∀ x, kpNumberFieldAdelicProjection D (σ x) = AdelicGL.rational K r x`.

## Results

- `adelicEquiv_mem_upperUnipotent`: under `GeneralLinearGroupPoints.adelicEquiv K r`, a point of
  `parabolicUnipotentImage K pB iUB` is an upper unitriangular adelic matrix. The proof
  identifies the composite `iUB ≫ pB` with the unipotent morphism of the block shape
  (`AdelicBlockEisensteinGeometry.blockUnipotentInclusion_comp`), reads the point through
  `AdelicBlockEisensteinGeometry.blockUnipotentPointsEquiv`, and uses that the unipotent subgroup
  of the singletons shape is `upperUnipotent r` (`BlockShape.singletons_unipotentSubgroup`).
- `kpBorelUnipotentMatrices : parabolicUnipotentImage K pB iUB →* upperUnipotent r (Adeles K)`:
  the restriction of `adelicEquiv` to the adelic unipotent radical, with `_val` and its continuity
  `continuous_kpBorelUnipotentMatrices` (from `GeneralLinearGroupPoints.adelicHomeomorph`).
- `kpArchimedeanCompact_eq_comap_ofInfinite`: the archimedean standard compact subgroup
  `kpArchimedeanCompact K r` is the preimage under the archimedean inclusion `ofInfinite` of the
  standard compact subgroup `AdelicBlockEisensteinGeometry.standardCompactPoints K r` of the
  adelic points (`standardCompactPoints_comap_ofInfinite`).
- `kpNumberFieldAdelicProjection_ker_le_center`: the kernel of the adelic projection of the cover
  lies in its center (`kpNumberFieldAdelicProjection_ker_commute`).
- `kpNumberFieldAdelicProjection_ker_pow_eq_one`: under `hA`, every element of that kernel is
  killed by `n` (`kpNumberFieldAdelicProjection_ker_pow`).
- `kpBorelUnipotentLift D hA : parabolicUnipotentImage K pB iUB →* D.cocycle.Extension`: the
  canonical lift `Langlands.Covering.GenuineAutomorphic.borelUnipotentSplitting` of the upper
  unitriangular adelic group to the cover, composed with `kpBorelUnipotentMatrices`. The canonical
  lift exists because the kernel is central and killed by `n` and the `n`-th power map of the
  upper unitriangular adelic group is bijective.
- `kpNumberFieldAdelicProjection_kpBorelUnipotentLift`: the projection of `kpBorelUnipotentLift D
  hA u` is `adelicEquiv K r u`.
- `rationalSubgroupEquiv_mem_upperUnipotent`: a rational point of the adelic unipotent radical
  corresponds, under `RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv K r`, to a rational upper
  unitriangular matrix. This follows from `adelicEquiv_mem_upperUnipotent`, the compatibility
  `adelicEquiv_rationalSubgroupEquiv`, and the injectivity of `K → 𝔸_K`.
- `isUnipotentLift_kpBorelUnipotentLift`: under `hOpen`, `hπ` and `hσ`, and for the topology
  `D.adelicTopology`,
  `IsUnipotentLift (kpCoverProjection D) (kpCoverRationalLift D σ) (parabolicUnipotentImage K pB iUB) (kpBorelUnipotentLift D hA)`.

## Proof of the unipotent-lift property

- Continuity: the cover is a topological group (`RestrictedProductCocycleData.adelic_isTopologicalGroup`,
  from `hOpen`) and its projection is a local homeomorphism
  (`kpNumberFieldAdelicProjection_isLocalHomeomorph`), so the canonical lift is continuous
  (`continuous_borelUnipotentSplitting`); compose with `continuous_kpBorelUnipotentMatrices`.
- Lift: `kpCoverProjection D` is `kpNumberFieldAdelicProjection D` followed by the inverse of
  `adelicEquiv`, so it sends `kpBorelUnipotentLift D hA u` to `u` by
  `kpNumberFieldAdelicProjection_kpBorelUnipotentLift`.
- Rationality: for a rational point `u`, `kpBorelUnipotentMatrices K r u` is the diagonal image
  `rationalUpperUnipotent g₀` of the rational upper unitriangular matrix
  `g₀ = rationalSubgroupEquiv K r ⟨u, hu⟩`. On such points the canonical lift agrees with the
  rational lift (`borelUnipotentSplitting_rational`, applied to the lift family
  `kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ`), because two homomorphisms from the
  rational upper unitriangular group, whose `n`-th power map is surjective, into the cover agree
  when their projections agree. The value `σ g₀` is `kpCoverRationalLift D σ ⟨u, hu⟩` by
  definition.
