# Curves with geometrically connected multiplication preimages generate: proof

Module `Langlands.AbelianScheme.ConnectedMultiplicationPreimageGenerationProof`,
namespace `Langlands.AbelianScheme`. The theorem

`connectedMultiplicationPreimageGeneration :
  ConnectedMultiplicationPreimageGenerationStatement.{u}`

proves the proposition of
`Langlands.AbelianScheme.ConnectedMultiplicationPreimageGenerationStatement`
(see `ConnectedMultiplicationPreimageGenerationStatement.md`) for every
universe `u`: for a field `k`, an abelian scheme `A` over `Spec k`, a smooth
proper geometrically connected curve `c : C ⟶ Spec k` with
`i : C ⟶ A.X.left` over `Spec k`, such that the fibre product
`A ×_{[n], A, i} C` is geometrically connected over `k` for every natural
number `n` with `(n : k) ≠ 0`, every homomorphism `f : B ⟶ A` of abelian
schemes over `Spec k` through which the difference map
`curveDifference A c i hi` factors (as `ψ ≫ hom f`) has surjective
underlying morphism `hom f`.

The density of prime-power torsion used below is `dense_locus_of_ne_zero`
in the module `Langlands.AbelianScheme.Tate.PrimeToCharacteristicTorsionDensity`
(see `Tate/PrimeToCharacteristicTorsionDensity.md`).

## Auxiliary results

They are in the namespace `Langlands.AbelianScheme.ConnectedMultiplicationPreimage`.
Here `K` is a field, a point of a scheme `X` over `Spec K` means a morphism
`Spec K ⟶ X`, and for `s : Spec K ⟶ S` and an abelian scheme `A` over `S`
the points of `A` over `s` are the morphisms `Over.mk s ⟶ A.X`, a group
under the group law of `A`. The first three results and
`exists_torsion_point_not_mem` assume that `K` is algebraically closed;
`curvePoint`, `curvePoint_div_mem` and the last two results hold for every
field.

- `exists_lift_of_mem_range`: a point `x : Spec K ⟶ Y` whose underlying
  point lies in the image of a morphism `g : X ⟶ Y` locally of finite type
  lifts through `g`. The base change of `g` along `x` is then surjective
  (`Scheme.Pullback.exists_preimage_pullback`), so it has a section by
  `Langlands.exists_point_lift_of_locallyOfFiniteType_surjective`.
- `mem_range_pointsHom_iff`: for a homomorphism `f : B ⟶ A` whose
  underlying morphism is locally of finite type, a point `x` of `A` over `s`
  is the image of a point of `B` over `s` if and only if the underlying
  point of `x` lies in the image of `hom f`. The nontrivial direction uses
  the previous lemma.
- `exists_pow_eq_of_mem_range_pointsHom`: if `(m : K) ≠ 0`, every point
  over `s` in the image of the points of `B` is the `m`-th power of a point
  in that image. The point of `B` is an `m`-th power by
  `algClosedPointDivisibility`.
- `curvePoint s c i hi P hP`: for a point `P : Spec K ⟶ C` with
  `P ≫ c = s`, the point `P ≫ i` of `A` over `s`; `curvePoint_left` records
  its underlying morphism.
- `curvePoint_div_mem`: if `ψ ≫ hom f = curveDifference A c i hi`, the
  quotient `i(P₁) / i(P₂)` of two such points lies in the image of the
  points of `B` over `s`; the preimage is `(P₁, P₂) ≫ ψ`. This uses that the
  difference map is the quotient `curveFirstPoint / curveSecondPoint`
  of the two coordinate points and `curveDifference_comp_hom`.
- `exists_torsion_point_not_mem`: let `s : Spec K ⟶ S` be surjective, `ℓ` a
  prime with `(ℓ : K) ≠ 0`, and `Z` a closed subset of the underlying space
  of `A` other than the whole space. Then some point `t` of `A` over `s`
  with `t ^ (ℓ ^ m) = 1` for some `m` has underlying point outside `Z`. The
  inverse image of the complement of `Z` in the base change `A_K` of `A`
  along `s` is open and nonempty (the projection to `A` is surjective), so
  by `dense_locus_of_ne_zero` it contains the point of an `ℓ`-power torsion
  section of `A_K`. `GroupScheme.baseChangePointsEquiv` turns this section
  into a point of `A` over `s` with the same order and with underlying point
  the projection of that point.
- `surjective_spec_field`: every morphism between spectra of fields is
  surjective.
- `exists_prime_cast_ne_zero`: every field has a prime `ℓ` with
  `(ℓ : k) ≠ 0`, for instance a prime larger than `ringChar k`.

## Proof of the theorem

Since `B` is proper over `Spec k` and `A` is separated, `hom f` is proper,
so its image `Z` is closed. Suppose that `hom f` is not surjective, so that
`Z` is not the whole space.

Let `K` be an algebraic closure of `k` and `s : Spec K ⟶ Spec k` the
induced morphism, which is surjective. Write `H` for the subgroup of points
of `A` over `s` that are images of points of `B` over `s`; by
`mem_range_pointsHom_iff`, a point over `s` lies in `H` exactly when its
underlying point lies in `Z`. Choose a prime `ℓ` nonzero in `k`. By
`exists_torsion_point_not_mem`, there are `m` and a point `t'` over `s` with
`t' ^ n = 1` for `n = ℓ ^ m` and `t' ∉ H`. Then `(n : k) ≠ 0`, so
multiplication by `n` is an isogeny (`multiplication_isIsogeny_of_ne_zero`)
and the set of points `t` over `s` with `t ^ n = 1` is finite
(`IsIsogeny.finite_ker_pointsHom`).

The curve `c` is smooth, hence locally of finite type, and geometrically
connected, hence surjective, so it has a point `P₀` over `s` (`Langlands.exists_point_lift_of_locallyOfFiniteType_surjective`).
Put `a₀ = i(P₀)` and choose `x₀` over `s` with `x₀ ^ n = a₀`
(`algClosedPointDivisibility`).

Let `Y` be the base change along `s` of `q : A ×_{[n], A, i} C ⟶ Spec k`
(the second projection followed by `c`), with structure morphism
`pY : Y ⟶ Spec K`. By hypothesis `q` is geometrically connected, so `Y` is
connected (`GeometricallyConnected.connectedSpace_of_subsingleton`); it is
locally of finite type over `Spec K`, hence a Jacobson space. Its two
coordinates are `X : Y ⟶ A` and `P : Y ⟶ C`, with `[n] ∘ X = i ∘ P`.
Regard `X` as a point of `A` over the object `pY ≫ s`. For each point `t`
of `A` over `s` let `Φ t = X / x₀ / t`, with `x₀` and `t` pulled back along
`pY`, and let `V t` be the inverse image of `Z` under the underlying
morphism of `Φ t`, a closed subset of `Y`.

For a point `y` of `Y` over `Spec K` (with `y ≫ pY = 𝟙`), let `u` be the
point `y ≫ X` of `A` over `s`. Pulling `Φ t` back along `y` gives
`u / x₀ / t`, so `y` lies in `V t` if and only if `u / x₀ / t ∈ H`. Moreover
`u ^ n = i(P(y))`, so `(u / x₀) ^ n = i(P(y)) / i(P₀)` lies in `H` by
`curvePoint_div_mem`. By `exists_pow_eq_of_mem_range_pointsHom` it equals
`h ^ n` for some `h ∈ H`, and `t = u / x₀ / h` satisfies `t ^ n = 1` and
`u / x₀ / t = h ∈ H`.

Let `W₁` be the union of the sets `V t` over the `t` with `t ^ n = 1` and
`t ∈ H`, and `W₂` the union over the `t` with `t ^ n = 1` and `t ∉ H`. Both
are finite unions of closed sets, hence closed. The two properties are
checked on closed points, which suffices because `Y` is Jacobson: every
nonempty locally closed subset contains a closed point
(`nonempty_inter_closedPoints`), and a closed point is the image of a
point over `Spec K` (`pointOfClosedPoint`), since `K` is algebraically
closed.

- `W₁ ∪ W₂ = Y`: at a closed point, the previous paragraph gives a `t` with
  `t ^ n = 1` and `y ∈ V t`.
- `W₁ ∩ W₂ = ∅`: if a closed point lies in `V t₁` and in `V t₂` with
  `t₁ ∈ H` and `t₂ ∉ H`, then `t₂ = (u / x₀ / t₁ · t₁) / (u / x₀ / t₂)`
  would lie in `H`.

So `W₁` is open and closed in `Y`. The points `(x₀, P₀)` and `(x₀ t', P₀)`
of `A ×_{[n], A, i} C` over `s` give points of `Y`; the first lies in
`V 1 ⊆ W₁` and the second in `V t' ⊆ W₂`. Since `Y` is connected and `W₁`
is nonempty, `W₁ = Y`, which then meets `W₂`: a contradiction. Hence
`hom f` is surjective.

## Relation to the source

J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (Storrs, 1984),
Springer 1986, author's revision of June 12, 2021 (registered as
`milne-jacobian-varieties-1986-author-2021`), final step of the proof of
Theorem 10.1 (PDF pp. 34–35). The proof follows the argument written out in
`ConnectedMultiplicationPreimageGenerationStatement.md`, which adapts that
step to multiplication by `n`: the preimage of the curve under `[n]` lies in
the finitely many disjoint cosets of the image of `f` lying over the coset
`a₀ + f(B)`, and meets two of them. Two implementation choices differ from
that account.

- Instead of comparing the numbers of `n`-torsion points of `A` and of the
  image of `f`, the torsion point `t'` outside the image comes from the
  density of `ℓ`-power torsion (`dense_locus_of_ne_zero`), which avoids
  constructing the image of `f` as an abelian subvariety.
- The cosets are replaced by the closed subsets `V t` of the geometric
  preimage `Y`, defined through the group law on points over `pY ≫ s`, and
  the covering and disjointness are checked at closed points of `Y`, which
  are points over `K` because `Y` is Jacobson and `K` is algebraically
  closed.

Of hypothesis 1 the proof uses only that `c` is smooth, hence locally of
finite type, and geometrically connected, hence surjective; together these
give the point `P₀`.
