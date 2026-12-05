# Morphisms that are injective or bijective on rational points

Module `Langlands.AlgebraicGeometry.RationalPointFiniteIso`, namespace
`Langlands.AlgebraicGeometry`. Throughout, `K` is an algebraically closed field
and `X`, `Z` are objects of `Over (Spec (CommRingCat.of K))`. A rational point of
`X` is a morphism `RationalPoint K X` over `Spec K` from the base to `X`. Its
underlying point is the image of the closed point of `Spec K`. A morphism
`π : Z ⟶ X` over `Spec K` acts on rational points by `p ↦ p ≫ π`.

The module proves two facts about such `π`:

- if `X` is locally of finite type over `K`, and `π` is locally of finite type
  and injective on rational points, then `π` is locally quasi-finite;
- if `π` is finite, `Z` is reduced, `X` is smooth and `K` has characteristic
  zero, and `π` is bijective on rational points, then `π` is an isomorphism.

## Injective on rational points

- `preimage_singleton_eq_of_injective_rationalPoints π hπ z hz`. Let `X` and `π`
  be locally of finite type, and let `π` be injective on rational points. If `z`
  is a closed point of `Z`, the fibre `π⁻¹ {π z}` is `{z}`.

  The point `z` is the underlying point of a rational point `p_z`
  (`ClosedRationalPoints.exists_rationalPoint_of_isClosed`). So `π z` is the
  underlying point of the rational point `p_z ≫ π` and is closed
  (`ClosedRationalPoints.isClosed_rationalPoint`). The fibre is therefore closed.
  Let `x` be a rational point whose underlying point lies in the fibre. Then `x ≫ π`
  and `p_z ≫ π` have the same underlying point, so they are equal (Mathlib's
  `ext_of_apply_closedPoint_eq`), and `x = p_z` by injectivity. The Jacobson
  lemma `ClosedRationalPoints.subset_singleton_of_rationalPoints` then puts the
  fibre inside `{z}`.

- `locallyQuasiFinite_of_injective_rationalPoints π hπ`: under the same
  hypotheses, `π` is locally quasi-finite. By Mathlib's
  `Scheme.Hom.quasiFiniteLocus_eq_top_iff`, it suffices that the quasi-finite
  locus of `π` is everything. Its complement is closed, and `Z` is a Jacobson
  space (`LocallyOfFiniteType.jacobsonSpace`). If the complement were nonempty, it
  would contain a closed point `z`. By the previous lemma the fibre through `z` is
  a single point. So `{z}` is open in the fibre, and `π` is quasi-finite at `z`
  (`Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber`), a contradiction.

## Bijective on rational points

- `isIso_left_of_bijective_ringPoints_of_isAffine f hf` (affine case). Let `K` have
  characteristic zero and let `f : V ⟶ U` be a finite morphism of affine schemes
  over `Spec K` with `V` reduced. Suppose that the coordinate ring
  `AffineCoordinateRing K U` is an integrally closed domain of finite type over
  `K`. If `f` is bijective on `K`-valued points `RingPoint K · K`, then `f.left` is
  an isomorphism. Through `affineSchemePointEquiv`, `K`-valued points of an affine
  scheme are `K`-algebra maps from its coordinate ring to `K`, compatibly with
  `affineCoordinatePullback f` (`affineSchemePointEquiv_natural`). So the
  hypothesis says that the coordinate-ring map is bijective on `K`-points.
  `FiniteBijectivePoints.bijective_algebraMap_of_bijective_points` makes it
  bijective. Then `f.left.appTop` is an isomorphism, and so is `f.left`, through
  Mathlib's `arrowIsoSpecΓOfIsAffine`.

- `bijective_ringPoint_of_bijective_rationalPoint π hπ`: bijectivity on rational
  points gives bijectivity on `K`-valued points `RingPoint K · K`. The two kinds of
  points correspond through `rationalPointEquiv`, compatibly with composition
  (`rationalPointEquiv_natural`).

- `bijective_comp_openOver_restrict π S hπ U f hf`. Let `π` be bijective on
  `S`-valued points, let `U` be an open of `X`, and let `f` be a morphism
  `openOver K Z (π⁻¹ U) ⟶ openOver K X U` compatible with the inclusions. Then `f`
  is bijective on `S`-valued points. Injectivity follows from injectivity of the
  inclusion of an open on points (`openPointMap_injective`). For surjectivity, an
  `S`-point `q` of `U` comes from an `S`-point `p` of `Z`. The range of `p` lies in
  `π⁻¹ U`, so `p` lifts to `π⁻¹ U` (`openPointLift`).

- `isIso_of_isFinite_of_bijective_rationalPoints π hπ` (main result). Let `K` have
  characteristic zero, let `X` be smooth over `Spec K`, let `Z` be reduced, and let
  `π : Z ⟶ X` be finite and bijective on rational points. Then `π.left` is an
  isomorphism.

  Being an isomorphism is local on the target
  (`IsZariskiLocalAtTarget.of_iSup_eq_top`). So it suffices to cover `X` by
  affine opens `U` over which `π` is an isomorphism. Every point `x` of `X` has an
  affine open neighbourhood `U` that is irreducible. Take `U` inside the open
  connected component `componentOpen` of `x`. That component is integral
  (`componentScheme_isIntegral_of_smooth`), so its nonempty opens are irreducible.
  The stalks of the smooth scheme `U` are integrally closed domains
  (`smoothNormalDomainStalks`). Since `U` is irreducible, its ring of sections is
  an integrally closed domain
  (`EtaleNormalLocallyIrreducible.isDomain_isIntegrallyClosed_sections`). It is of
  finite type over `K` (`affineCoordinate_finiteType_iff`). The restriction
  `π⁻¹ U ⟶ U` is finite, its source is affine and reduced, and it is bijective on
  `K`-valued points by the two previous lemmas. The affine case applies.

## Provenance

These are standard facts about varieties over an algebraically closed field. A
morphism of finite type that is injective on closed points has finite fibres. A
finite morphism from a reduced scheme onto a normal variety that is bijective on
closed points is an isomorphism in characteristic zero; this is a case of Zariski's
Main Theorem. The hypotheses that the source is reduced and that `π` is locally of
finite type are needed: the finite morphism `Spec (K[ε]/(ε²)) → Spec K` is bijective
on closed points but not an isomorphism, and the map `Spec (K ⊕ V) → Spec K`, for an
infinite-dimensional square-zero ideal `V`, has a single `K`-point but is not
locally of finite type, hence not locally quasi-finite. The proofs here are
assembled from Mathlib's quasi-finite locus and Jacobson-space API, the Library's
rational-point and coordinate-ring API, and the commutative algebra of
`Langlands.CommutativeAlgebra.FiniteBijectivePoints`. They transcribe no source
proof.
