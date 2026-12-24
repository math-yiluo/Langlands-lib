# Rational Cartan classes and finite rational Weyl groups (proof)

The module `Langlands.Endoscopy.LieKernel.CartansProof` proves
`Langlands.Endoscopy.LieKernel.CartansStatement` (module
`Langlands.Endoscopy.LieKernel.Cartans`, see [the statement page](Cartans.md)) as the
theorem `Langlands.Endoscopy.LieKernel.cartans`.

## Statement

Let `F` be a nonarchimedean local field of characteristic zero and `G` a connected
reductive group over `F`. Then:

- `Nonempty (Cartans G)`: there is a finite list of regular points `X_1, …, X_n` of the
  Lie algebra such that every regular `X` has its stabilizer `T_X` in `G(F)` rationally
  conjugate to some `T_{X_i}` (`SendsTorus G X_i X g` for some `g ∈ G(F)`), and two
  listed points with rationally conjugate stabilizers are equal;
- for every regular `X`, `0 < weylOrder G X`: the stabilizer `T_X` has finite index in
  its normalizer `N_{G(F)}(T_X)`.

These are the finiteness facts behind the Cartan sum and the rational Weyl denominators
of J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie
p-adiques* (1995), I.6(2), pp. 45–46. The proof below follows the standard arguments
and uses only results already in the Library.

## Stabilizers as points of maximal tori

For a regular point `X`, `Regular G X` supplies a maximal torus `t : S → G` defined over
`F` that represents the Lie-element centralizer of `X` (`IsRepresentedBy`: `t` is a
monomorphism with image that centralizer). By `Weighted.RationalLie.stabilizer_eq_elementCentralizer`
([RationalLieStabilizer](../Weighted/RationalLieStabilizer.md)) the stabilizer
`torus G X` is the group of `F`-points of the centralizer, so `CartansProof.torus_eq_range`
identifies it with the `F`-points of the image of `t`. The helper
`CartansProof.comp_innerIso` records that on `F`-points the inner automorphism of
`g ∈ G(F)` is conjugation `z ↦ g z g⁻¹`.

## The finite transversal

- `CartansProof.sendsTorus_of_subgroupConjugate`: if `t` and `t'` represent the
  centralizers of `X` and `Y`, and `g ∈ G(F)` conjugates `t` onto `t'`
  (`SubgroupConjugate t t'`: `t ≫ Int(g)` is `t'` up to an isomorphism of sources), then
  the image of `t ≫ Int(g)` equals the image of `t'`, and comparing `F`-points gives
  `SendsTorus G X Y g`, that is `z ∈ T_X ↔ g z g⁻¹ ∈ T_Y`.
- `CartansProof.cartanSetoid G` is the equivalence relation on regular points
  "`X ~ Y` if `SendsTorus G X Y g` for some `g ∈ G(F)`": reflexive with `g = 1`,
  symmetric with `g⁻¹`, transitive with products.
- `CartansProof.finite_cartanQuotient`: by `maximalTorusRationalConjugacyFiniteness`
  ([proof page](../../GroupScheme/Rational/MaximalTorusRationalConjugacyFinitenessProof.md);
  D. Renard, *Représentations des groupes réductifs p-adiques*, V.2.1) there are maximal
  tori `j_1, …, j_n` over `F` such that every maximal torus over `F` is rationally
  conjugate to one of them. Choosing, for each regular `X`, an index `a` with the torus
  representing its centralizer conjugate to `j_a` gives a map from the quotient by
  `cartanSetoid G` to `Fin n`. It is injective: equal indices give two representatives
  conjugate to the same `j_a`, hence to each other, and the previous item makes the two
  points equivalent. Hence the quotient is finite.
- `CartansProof.nonempty_cartans` enumerates the finite quotient by `Finite.equivFin`
  and lists one representative point of each class. Every regular point is equivalent to
  the representative of its class, and two listed points that are equivalent lie in the
  same class, hence have the same index.

## Finiteness of the rational Weyl group

- [`QuadraticAnisotropicToralKernel.baseChange_map_injective`](../../GroupScheme/Rational/NumberFieldQuadraticAnisotropicToralKernelReduction.md):
  for a field extension `K/F`, base change along `Spec K → Spec F` is injective on
  homomorphisms of group schemes. The map of spectra is faithfully flat and quasi-compact
  (`fieldExtension_fpqc`), so pullback is faithful on the underlying maps of schemes.
- `CartansProof.relativeWeylGroupFieldExtend_injective`: the scalar-extension
  homomorphism `relativeWeylGroupFieldExtend`
  ([SplitTorusNormalizerBaseChange](../../Geometry/Building/SplitTorusNormalizerBaseChange.md)),
  from the quotient `relativeWeylGroup t` of the normalizer points by the centralizer
  points of `t` over `F` to the same quotient for the base change of `t` to `K`, is
  injective. If the image of a normalizer point `n` centralizes the base change of `t`,
  then the base changes of `t ≫ Int(n)` and of `t` agree (`baseChange_innerIso_hom`,
  `rationalExtend_eq_baseChangeBasePoint`), so `n` centralizes `t` by the previous item.
- `CartansProof.finite_relativeWeylGroup`: for a maximal torus `t` of a connected
  reductive group over any field `F`, `relativeWeylGroup t` is finite. It injects into the
  corresponding quotient over an algebraic closure, which is finite by
  `finite_geometricWeylGroup` ([TorusWeylGaloisAction](../../GroupScheme/Rational/TorusWeylGaloisAction.md)).
- `CartansProof.mem_normalizerPoints`: over a nonarchimedean local field, a point
  `n ∈ G(F)` normalizing the group `T(F)` of `F`-points of the image of a maximal torus
  `t` is a normalizer point of `t` (`normalizerPoints t`). For `g` normalizing `T(F)`, the
  `F`-points of the image of `t ≫ Int(g)` lie in `T(F)`. A torus is smooth and connected
  and `t` is a closed immersion, so `SubgroupFunctor.range_le_of_localField_points`
  (density of `F`-points) gives the inclusion of the image of `t ≫ Int(g)` in the image
  of `t` as subgroup functors. Applied to `n` and `n⁻¹`, this gives the two inclusions
  required by `torusNormalizer_le_normalizerPoints`.
- `CartansProof.finite_weyl`: let `T = T(F)` and `N = N_{G(F)}(T)`. Send `n ∈ N` to the
  class of `n` in `relativeWeylGroup t`, using the previous item. If `n, m ∈ N` have the
  same class, then `n⁻¹ m` is a centralizer point of `t`, hence lies in the torus
  centralizer `torusCentralizer t` (`centralizerPoints_le_torusCentralizer`), which is the
  image of `t` by `maximalTorusCentralizer`. So `n⁻¹ m ∈ T`, and conjugating by `n`,
  which normalizes `T`, gives `m n⁻¹ ∈ T`. Thus `n` and `m` have the same image in
  `LeftQuotient (T.subgroupOf N)`, the quotient by `QuotientGroup.rightRel`. Composing
  with a choice of representatives gives an injection of this quotient into the finite
  group `relativeWeylGroup t`, so the quotient is finite.

## The theorem

`cartans` takes the first clause from `nonempty_cartans`. For the second, a regular `X`
comes with a maximal torus `t` representing its centralizer. `torus_eq_range` rewrites
`weylOrder G X` as `Nat.card` of `LeftQuotient (T.subgroupOf N)` for the `F`-points `T`
of the image of `t`. This quotient is finite by `finite_weyl` and nonempty (it contains
the identity coset), so `Nat.card_pos` gives `0 < weylOrder G X`.
