# Zariski closures of continuous families of complex points

Module `Langlands.AbelianScheme.ComplexPointClosure`, namespace
`Langlands.AbelianScheme.ComplexPointClosure`. It imports
`Langlands.AbelianScheme.ComplexProjectiveRatios` (for `isClosed_pointLocus`),
`Langlands.GroupScheme.RationalMonoidClosure` (for `exists_rationalMonoidClosure`),
`Langlands.GroupScheme.FiniteTypeIdentityComponent` (for `finiteTypeIdentityComponent`),
`Langlands.GroupScheme.Absolute.FiniteIndexQuotientProperProof` (for
`FiniteIndexTransfer.exists_lift_of_range_subset`) and
`Langlands.CategoryTheory.GroupObjectDescent` (for `commMonObjOfMono`).

The complex points `ComplexPoints X` of an abelian scheme `X` over `ComplexBase = Spec ℂ`
carry the topology `complexPointTopology X`, used as a local instance. Let
`ψ : (Fin d → ℂ) →+ ComplexPoints X` be continuous. The module shows that the identity
component of the Zariski closure of the points `ψ x` is an abelian scheme `H` with a
closed immersion into `X`, and that every `ψ x` is a complex point of `H`. It also proves
that a homomorphism of abelian schemes over `ℂ` that is surjective on complex points is
surjective as a morphism of schemes.

## Definitions and results

- `location p : X.X.left`: the point of the underlying scheme at which the complex point
  `p` lies, the image of the closed point of `Spec ℂ`. `location_complexPointMap`: for
  `J : Y ⟶ X`, `location (complexPointMap J p) = hom J (location p)`.
- `exists_complexPointMap_eq`: let `J : Y ⟶ X` be a homomorphism of abelian schemes over
  `ComplexBase` with `IsClosedImmersion (hom J)`. A complex point `q` of `X` with
  `location q ∈ Set.range (hom J)` equals `complexPointMap J p` for some complex point
  `p` of `Y`.
- `exists_closure`: for a continuous additive `ψ : (Fin d → ℂ) →+ ComplexPoints X`
  there are an abelian scheme `H` over `ComplexBase` and `J : H ⟶ X` such that
  - `hom J` is a closed immersion;
  - for every `x` there is `p` with `complexPointMap J p = ψ x`;
  - for every complex point `p` of `H`, `location (complexPointMap J p)` lies in the
    closure of `location '' Set.range ψ`.
- `surjective_of_complexPointMap`: if `π : Y ⟶ X` is a homomorphism of abelian schemes
  over `ComplexBase` and `complexPointMap π` is surjective, then `hom π` is surjective.

## Proofs

`exists_complexPointMap_eq`. The scheme `Spec ℂ` has one point, so the range of the
morphism `q.toMul.left` is `{location q}`, contained in the range of `hom J`. `Spec ℂ` is
reduced, so `exists_lift_of_range_subset` lifts this morphism through the closed
immersion `hom J`. The lift is a morphism over `Spec ℂ` because `J` and `q` are, and it
is the required point `p`.

`exists_closure`. The points `(ψ x).toMul` form a submonoid `M` of the rational points of
`X.toGrp`, since `ψ` is additive. `exists_rationalMonoidClosure` over the algebraically
closed field `ℂ` gives a smooth group scheme `G` and a closed subgroup `j : G ⟶ X.toGrp`
whose range is the Zariski closure of the locations of the points of `M`. These
locations are the set `location '' Set.range ψ`. Let `H` be the identity component
`finiteTypeIdentityComponent G`, with inclusion `ι₀`, and put `J = ι₀ ≫ j`, a closed
immersion. `H` is an abelian scheme:

- it is commutative by `commMonObjOfMono`, because `J` is a monomorphic homomorphism
  into the commutative group scheme `X`;
- its structure morphism is `ι₀` followed by that of `G`, so it is smooth;
- its structure morphism is `J` followed by that of `X`, so it is proper;
- it is geometrically connected, by the instance on `finiteTypeIdentityComponent`.

The range of `hom J` is the image under `j` of the identity component `identitySet G`.

Every `ψ x` lies on `H` by connectedness of `ℂᵈ`. The set `identitySet G` is open and
closed in `G` (`isClopen_identitySet`). Since `j` is a closed embedding, the images `Z₀`
and `Z₁` of `identitySet G` and of its complement are closed in `X`. Every
`location (ψ x)` lies in the range of `j`, so it lies in `Z₁` exactly when it does not
lie in `Z₀`. By `isClosed_pointLocus` and continuity of `ψ`, the set
`S₀ = {x | location (ψ x) ∈ Z₀}` and its complement are both closed. `S₀` contains `0`,
because `ψ 0 = 0` is the image of the identity of `H`. As `Fin d → ℂ` is connected,
`S₀` is everything, and `exists_complexPointMap_eq` gives the lifts. For the last
assertion, `location (complexPointMap J p)` equals `j (ι₀ (location p))`. It lies in the
range of `j`, which is the closure.

`surjective_of_complexPointMap`. The scheme `X` is locally of finite type over `ℂ`, so
it is a Jacobson space. The composite of `hom π` with the structure morphism of `X` is
the structure morphism of `Y`, which is proper. Since `X` is separated, `hom π` is
universally closed (`UniversallyClosed.of_comp_of_isSeparated`), so its range is closed.
Every closed point `z` of `X` is the location of a complex point: Mathlib's
`pointOfClosedPoint` gives a morphism `Spec ℂ ⟶ X` over `Spec ℂ` through `z`. By
hypothesis this point is the image of a complex point of `Y`, so `z` lies in the range
of `hom π`. The closed points of a Jacobson space are dense (`closure_closedPoints`), so
the closed range is all of `X`.

## Provenance (derived)

The statements are internal to the Library and serve the algebraicity proof of
`Langlands.AbelianScheme.ComplexHomAlgebraicityProof`. Mathematically: the Zariski
closure of a subgroup of the rational points of a group variety is an algebraic
subgroup, and its identity component is an abelian subvariety when the ambient group
is an abelian variety. A connected family of points through the origin stays inside
the identity component. A proper morphism of varieties over an algebraically closed
field that is surjective on closed points is surjective.
