# Descent of a polarization along a surjective étale map

Let `p : U ⟶ B` be a morphism of schemes, `A` an abelian scheme over `U` with a Čech datum
`D : Datum p A.toGrp`, a dual witness `W` and a map `lam : A ⟶ W.dual P` preserved by the
datum (`PolarizedEtaleDescentCompatible P D W lam`). Let `A₀` be an abelian scheme over `B`
with an isomorphism `e : (baseChange p).obj A₀ ≅ A` compatible with the canonical datum of
`A₀` and `D` (`he`), and let `V` be a dual witness for `A₀`. This module constructs, for
étale surjective `p`, the map `descendedMap e V he hcompat : A₀ ⟶ V.dual P` whose pullback
along `p` is the transport of `lam` along `e`, and shows that it is a polarization when
`lam` is. It is internal derived content: the classical descent of a homomorphism to the
dual along an étale cover, using the Library's étale homomorphism descent and the coherence
of dual base change.

## Transport and pullback of dual-valued maps

For an isomorphism `e : A ≅ B` and dual witnesses, `DualWitness.transportMap P e WA WB lam`
is `e.hom ≫ lam ≫ WA.map P WB e.hom`.

- `transportMap_transportMap`: transport along `e` after transport along `e'` is transport
  along `e ≪≫ e'`, by `DualWitness.map_comp`.
- `pullbackMap_transportMap`: the pullback along `c` of a transported map is the transport,
  along the base-changed isomorphism, of the pulled-back map, by
  `DualWitness.baseChangeIso_naturality`.
- `hom_baseChangeMap_fst`: the scheme map of a base-changed homomorphism, followed by the
  first projection, is the first projection followed by the scheme map.

## The upstairs map and its two pullbacks to the overlap

`upstairsMap e V` is `DualWitness.transportMap P e (V.pullback P p) W lam`, a map from the
base change of `A₀` to the dual of the pullback dual witness. `canonicalIso A₀` is the
canonical isomorphism `canonicalOverlap p A₀.toGrp` between the two pullbacks of
`(baseChange p).obj A₀` to the overlap, as an isomorphism of abelian schemes.

`overlapMap_eq` compares the two ways of moving the upstairs map to the base change of `A₀`
along `fst p ≫ p`: through the first projection and the comparison
`κ₁ = baseChangeCompIso p (fst p) A₀`, and through the second projection and
`κ₁ ≪≫ canonicalIso A₀`. By `pullbackMap_transportMap` and `transportMap_transportMap`,
both are transports of `W.pullbackMap P (snd p) _ lam`, the first after rewriting
`W.pullbackMap P (fst p) _ lam` with the compatibility `hcompat`. The two isomorphisms
along which they are transported agree because of the compatibility `he` of `e`.

## Compatibility with the canonical descent data

- `isIso_hom`: the scheme map of an isomorphism of abelian schemes is an isomorphism.
- `hom_kappa₁_fst`, `hom_kappa₁_snd`, `hom_canonicalIso_fst`, `hom_kappa₂_fst`,
  `hom_kappa₂_snd`, `hom_kappa₂_fst_eq_map`: `κ₁` and `κ₁ ≪≫ canonicalIso A₀` lie over the
  canonical maps of fibre products (from the published `ZariskiGluing.hom_baseChangeCompIso_fst`
  and `canonicalOverlap_fst`).
- `hom_ext_of_fst_fst`: homomorphisms into an iterated base change `r^*(p^*Y)` are
  determined by their composite with the projection to `Y`.
- `lhs_fst`, `rhs_fst`: the projections to `D₀` of the two sides of the compatibility
  condition for a homomorphism `F : p^*A₀ ⟶ p^*D₀`.
- `compat_of_overlap`: `F` is compatible with the canonical overlap isomorphisms of `A₀`
  and `D₀` if some homomorphism `G` over `fst p ≫ p` lies over `F` along both projections
  of the overlap. After `hom_ext_of_fst_fst` and cancelling the isomorphism `κ₁`, both
  sides become the projection of `G`.
- `upstairs_compatible`: the upstairs map followed by the inverse of the dual base-change
  isomorphism `V.baseChangeIso P p (V.pullback P p)` satisfies this condition. The
  homomorphism `G` is the common value of `overlapMap_eq`, moved into the base change of
  `V.dual P`; the published `ZariskiGluing.polarization_overlap`, applied to the first and
  to the second projection, shows that it lies over the map along both projections.
- `compatible_of_eq` restates the condition as `Compatible` for the underlying group
  schemes and the canonical data `canonicalDatum`.

## The descended map

For étale surjective `p`:

- `descendedMap e V he hcompat` is the homomorphism of abelian schemes given by the
  published `EtaleHomDescent.hom` applied to the compatible map of `upstairs_compatible`.
  `baseChange_map_descendedMap` (from `EtaleHomDescent.baseChange_hom`) recovers that map
  after base change along `p`.
- `pullbackMap_descendedMap`: `DualWitness.transportMap P e (V.pullback P p) W lam` equals
  `V.pullbackMap P p (V.pullback P p) (descendedMap e V he hcompat)`, since the dual
  base-change isomorphism cancels.
- `isPolarization_descendedMap`: if `lam` is a polarization, so is the descended map. Its
  pullback along `p` is a transport of `lam`, a polarization by the published
  `DualWitness.isPolarization_transportMap`, and polarizations descend along surjective
  étale maps by `DualWitness.isPolarization_of_etale` (module
  `PolarizedFiniteLevel.EtaleLocality`).
