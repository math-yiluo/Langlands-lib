# Density of prime-power torsion for primes invertible in the field

Module `Langlands.AbelianScheme.Tate.PrimeToCharacteristicTorsionDensity`,
namespace `Langlands.AbelianScheme.Tate.PrimePowerTorsion`. The universe `u`
is arbitrary throughout.

## Main result

`dense_locus_of_ne_zero A p hp`: let `K` be an algebraically closed field,
`A` an abelian scheme over `Spec K`, `p` a natural prime (`[Fact p.Prime]`)
and `hp : (p : K) ≠ 0`. Then `PrimePowerTorsion.locus A p`, the set of
underlying points of the sections of `A` over `Spec K` killed by some power
`p ^ n`, is dense in the underlying space of `A`.

The module `PrimePowerTorsionDensity` proves the same density as
`dense_locus` under the assumption `[CharZero K]`. In those proofs
characteristic zero is used only to know that `p` is nonzero in `K`; this
module replaces it by the hypothesis `(p : K) ≠ 0`, so the result also covers
every prime different from the characteristic of a field of positive
characteristic.

## The intermediate results

The torsion-specific intermediate results below assume that `K` is
algebraically closed and `(p : K) ≠ 0`. The topological lemma
`connectedSpace_of_dense_iterate_fixed` involves no field or prime; its
hypotheses are stated in its own item.

- `image_locus_multiplication_of_ne_zero`: multiplication by `p` maps the
  torsion locus onto itself. One inclusion is
  `multiplication_prime_mapsTo_locus`. For the other, a section `s` with
  `s ^ (p ^ n) = 1` is `t ^ p` for some section `t`, by
  `algClosedPointDivisibility`; then `t ^ (p ^ (n + 1)) = 1`, and the
  multiplication morphism sends the point of `t` to the point of `s`.
- `preimage_closure_locus_multiplication_of_ne_zero`: the inverse image of
  the closure of the locus under multiplication by `p` is the closure.
  Multiplication by `p` is étale (`multiplication_etale_of_field`), hence
  open, so the inverse image of the closure is the closure of the inverse
  image; `preimage_locus_subset_closure` and
  `multiplication_prime_mapsTo_locus` give the two inclusions.
- `image_closure_locus_multiplication_of_ne_zero`: the image of the closure
  is the closure. Multiplication by `p` is finite
  (`multiplication_isFinite_of_ne_zero`), hence closed, so the image of the
  closure is the closure of the image of the locus, which is the locus.
- `connectedSpace_of_dense_iterate_fixed`: a purely topological lemma. If a
  noetherian space `X` has a continuous surjective self-map `f` fixing a
  point `e`, and every point of a dense set `T` reaches `e` under some
  iterate of `f`, then `X` is connected. The connected components of a
  noetherian space are open and finite in number; `f` induces a surjective,
  hence injective, map on them that fixes the component of `e`. Injectivity
  of its iterates puts every point of `T` in the component of `e`, which is
  closed, so density of `T` makes it all of `X`.
- `isConnected_closure_locus_of_ne_zero`: the closure of the locus is
  connected. The underlying space of `A` is noetherian (quasi-compact and
  locally noetherian), so the closure is a noetherian space. Multiplication
  by `p` restricts to a continuous surjective self-map of the closure
  (`image_closure_locus_multiplication_of_ne_zero`) fixing the identity
  point, and a point of a section killed by `p ^ n` goes to the identity
  point under the `n`-th iterate (`multiplication_prime_iterate_section`).
  The previous lemma applies to the dense subset given by the locus.
- `closureAbelianScheme_exists_of_ne_zero`: there are an abelian scheme `B`
  over `Spec K` and a homomorphism `f : B ⟶ A` whose underlying morphism is
  a closed immersion with image the closure of the locus. The commutative
  group scheme of `closureGroupScheme_exists` (module
  `PrimePowerTorsionGeometry`, valid over every algebraically closed field)
  is smooth and proper with this image; its underlying space is
  homeomorphic to the closure, which is connected, and a connected scheme
  over an algebraically closed field is geometrically connected
  (`Langlands.AlgebraicGeometry.algClosedConnected`). So it is an abelian
  scheme.

## Proof of density

`dense_locus_of_ne_zero` follows the proof of `dense_locus`. Let `B ⟶ A`
be the closed abelian subscheme of `closureAbelianScheme_exists_of_ne_zero`,
and let `gA` and `gB` be the relative dimensions of `A` and `B`
(`exists_hasRelativeDimension`). Since `p ^ 1` is nonzero in `K`, the
torsion-count theorem `natCard_level_eq_of_cubePullback_of_ample`, with the
inputs `GroupScheme.fieldCubePullback` and
`GroupScheme.algebraicallyClosedFieldAmpleExistence`, gives `p ^ (2 * gA)`
sections of `A` and `p ^ (2 * gB)` sections of `B` killed by `p`. The
closed immersion contains the torsion locus in its image, so
`levelComparison` puts the two sets of sections in bijection. As `p ≥ 2`,
the exponents agree and `gB = gA`. A closed immersion between abelian
schemes of the same dimension over a field is an isomorphism
(`fieldEqualDimensionClosedImmersion`), so its image, the closure of the
locus, is the whole space.

## Relation to the source

This is a generalization of the modules `PrimePowerTorsionClosure`,
`PrimePowerTorsionGeometry` and `PrimePowerTorsionDensity`, which state the
corresponding results over algebraically closed fields of characteristic
zero, to primes that are nonzero in the field. The literature statement is
the prime-to-characteristic torsion density in Edixhoven, van der Geer and
Moonen, *Abelian Varieties*, preliminary version, Chapter V, §3,
Theorem (5.30), printed p.84 / PDF p.88
(`edixhoven-vandergeer-moonen-abelian-varieties-draft`). The connected-component
argument above is the implemented route; it is not the proof in that source.
