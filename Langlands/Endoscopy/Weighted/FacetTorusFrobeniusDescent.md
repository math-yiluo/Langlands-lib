# Frobenius descent of closed homomorphisms from split tori

Let `k` be a finite field, `K = AlgebraicClosure k`, and `b = algebraBaseMap k K`
the base map `Spec K → Spec k`. The module proves the following. Let `S` be a
commutative group scheme over `k` that is a split torus, and `G` an affine group
scheme over `k`. Let `f : S_K → G_K` be a closed subgroup inclusion between the
base changes. Suppose `f` commutes with the arithmetic Frobenius on geometric
points. Then `f` is the base change of a closed subgroup inclusion `S → G`
(`Langlands.Endoscopy.Weighted.Facet.splitTorusHom_descent`).

Points are read through the identifications
`Lie.affineBaseChangeEquiv k K M K : Lie.AffinePoints M_K K ≃* Lie.AffinePoints M K`.
The Frobenius hypothesis says, for every `x : GeometricLie.Points K S`,

    φ_G(φ_S⁻¹(Fr • x) ≫ f) = Fr • φ_G(φ_S⁻¹(x) ≫ f),

where `Fr = arithmeticFrobenius k` acts by precomposition with its spectrum map.

## Declarations

- `Langlands.GroupScheme.Descent.GaloisHom.exists_hom_of_frobenius`: let `k` be a
  finite field and `L/k` a Galois extension. Let `G` and `H` be affine group
  schemes over `k`, and `f : G_L → H_L` a homomorphism. Suppose `f` commutes with
  the canonical descent isomorphisms of the Frobenius automorphism
  `FiniteField.frobeniusAlgEquivOfAlgebraic k L`. Then `f` is the base change of
  a homomorphism `G → H`. Here `descentBaseChangeIso` identifies the pullback
  along `Spec σ` with the original base change.
- `Langlands.Endoscopy.Weighted.Facet.arithmeticFrobenius_eq_frobeniusAlgEquivOfAlgebraic`:
  `arithmeticFrobenius k` is `FiniteField.frobeniusAlgEquivOfAlgebraic k K`.
- `Langlands.Endoscopy.Weighted.Facet.arithmeticFrobenius_smul_left`: on a
  geometric point `y`, the scheme map of `arithmeticFrobenius k • y` is
  `galoisBaseMap k K σ ≫ y.left`, with `σ` the Frobenius automorphism.
- `Langlands.Endoscopy.Weighted.Facet.frobenius_descent_comm_of_points`: let `S`
  and `G` be group schemes over a finite field `k`, with `G` affine. Assume that
  `S_K` is reduced and locally of finite type over `K`. Then the point-level
  Frobenius hypothesis above implies the scheme-level compatibility of `f` with
  the Frobenius descent isomorphisms.
- `Langlands.Endoscopy.Weighted.Facet.splitTorusHom_descent`: the main result
  stated above.

## Proof

`exists_hom_of_frobenius` follows the proof of
`Langlands.GroupScheme.Descent.GaloisHom.exists_hom`. The only change is that
the descent of the graph uses
`Descent.GaloisInvariantClosedSubgroup.exists_descent_of_frobenius`, which over a
finite field needs invariance under the Frobenius automorphism alone. In detail,
the graph `HomScheme.graphHom f`, composed with the inverse of
`baseChangeTensorIso`, is a closed subgroup of `(G × H)_L`. By
`graphHom_descent`, its transport under `Spec σ` agrees with it up to the descent
isomorphism. So its all-test range is invariant under the Frobenius transport,
and `exists_descent_of_frobenius` descends it to a closed subgroup `R → G × H`
over `k`. The first projection `R → G` becomes an isomorphism after base change.
By `isIso_of_baseChange` along the fpqc map `b`, it is an isomorphism over `k`.
Its inverse followed by the second projection is the required homomorphism.

`frobenius_descent_comm_of_points` proves the scheme-level identity
`(Spec σ)^* f ≫ d_G = d_S ≫ f` in the equivalent form
`d_S⁻¹ ≫ (Spec σ)^* f ≫ d_G = f`. Here `d_S` and `d_G` are the descent
isomorphisms `descentBaseChangeIso b (Spec σ) _`. The source `S_K` is reduced and
locally of finite type over the algebraically closed field `K`, and the target
`G_K` is separated. So `hom_ext_rationalPoints` reduces the identity to
`K`-points `z` of `S_K`. A `K`-point of `G_K` is determined by its projection to
`G` (`baseChangeBasePointsEquiv`). Applying `descentBaseChangeIso_hom_fst` and
the naturality of the first projection of the base change, the left side of the
identity at `z` becomes `w ≫ f ≫ pr_G`. Here `w` is the first projection of
`d_S⁻¹(z)`, a map `Spec K → S_K` over `Spec σ`.

Write `z'` for `z` read as an affine point. Let `y₀ = Fr⁻¹ • φ_S(z')`, so that
`Fr • y₀ = φ_S(z')`. The pullback square of `S_K` shows that
`w = Spec σ ≫ φ_S⁻¹(y₀)`. For the projections to `S`, this uses
`descentBaseChangeIso_hom_fst` and `arithmeticFrobenius_smul_left`. For the
projections to `Spec K`, it uses `pullback.condition`. The Frobenius hypothesis
at `y₀`, read on underlying scheme maps with `Lie.affineBaseChangeEquiv_left`,
says that `z ≫ f ≫ pr_G` equals `Spec σ ≫ φ_S⁻¹(y₀) ≫ f ≫ pr_G`. Together these
give the identity at `z`.

`splitTorusHom_descent` combines the two results. A split torus is affine and
smooth (`IsSplitTorus.isAffineHom`, `IsSplitTorus.smooth`). Hence `S_K` is
smooth over `K`, so it is locally of finite type, and it is reduced by
`SmoothReducedProof.isReduced_of_smooth_over_field`. So
`frobenius_descent_comm_of_points` applies, and `exists_hom_of_frobenius` gives
`g : S → G` with base change `f`. Closedness of `g` follows from closedness of
`f` by `IsClosedSubgroup.of_baseChange_of_isAffine` along the flat surjective map
`b` (`fieldExtension_fpqc`). Both `S` and `G` are affine.

## Mathematical origin

This is the standard Galois descent of morphisms for the extension
`AlgebraicClosure k / k`. Over a finite field, the absolute Galois group is
topologically generated by the Frobenius automorphism. So compatibility with
the Frobenius alone suffices: a closed subgroup of `X_K` is defined over `k`
once it is stable under the Frobenius. The point-level formulation is
equivalent to the scheme-level one because a morphism out of a reduced scheme,
locally of finite type over an algebraically closed field, is determined by its
values on rational points.
