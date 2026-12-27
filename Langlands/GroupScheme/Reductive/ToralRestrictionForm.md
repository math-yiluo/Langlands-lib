# Restriction of an invariant form to the toral Lie algebra

Let `G` be a group over a field `k` with a split pinning `p`, whose maximal split torus is
`T = p.torus` with inclusion `p.inclusion : T ⟶ G`. By `Langlands.GroupScheme.ToralCoordinates`,
the toral coordinates identify `Lie(T)(k)` with `Hom(X^*(T), k)`. The module restricts bilinear
forms on `Lie(G)(k)` to `Hom(X^*(T), k)` along this identification and proves the two properties
of the restriction used in the classical description of invariant forms on a split reductive
Lie algebra: the restriction of an invariant nondegenerate form to a split Cartan subalgebra is
nondegenerate and Weyl invariant. It also derives bracket invariance from invariance under the
adjoint action of `G(k)`.

## Declarations

Namespace `Langlands.GroupScheme.ToralRestrictionForm`.

- `lie_invariant_of_adjoint`: if `k` is infinite, `G` is connected reductive and locally of finite
  type, and `D` is a bilinear form on `Lie(G)(k)` with `D (Ad g x) (Ad g y) = D x y` for all
  `g ∈ G(k)`, then `D ⁅z, x⁆ y + D x ⁅z, y⁆ = 0` for all `z x y`.
- `toralEmbedding p : (characterLattice p.torus →+ k) →ₗ[k] Lie(G)(k)`: the image under the
  differential of `p.inclusion` of the tangent vector of `T` with toral coordinates `U`.
- `toralEmbedding_eq`, `toralVector_eq`: the toral embedding of `U` is `Ngo.toralVector p ξ` for
  every tangent vector `ξ` of `T` with coordinates `U`, and conversely.
- `toralEmbedding_injective`: the toral embedding is injective (the inclusion of the torus is a
  monomorphism).
- `range_toralEmbedding`: for `G` locally of finite type, the range of the toral embedding is the
  weight space `weightSpace p.inclusion 0`.
- `toralForm p D := D.compl₁₂ (toralEmbedding p) (toralEmbedding p)`, with `toralForm_apply` and
  `toralForm_toralVector` (its value on the coordinates of two tangent vectors `ξ`, `ζ` is
  `D (toralVector p ξ) (toralVector p ζ)`), and `toralForm_isSymm`.
- `toralForm_weyl`: if `D` is `Ad(G(k))`-invariant, then for every element `w` of the Weyl group of
  `p.rootDatum`,
  `toralForm p D (U ∘ w) (V ∘ w) = toralForm p D U V`, where `U ∘ w` is
  `U.comp w.val.weightEquiv.toLinearMap.toAddMonoidHom`.
- `toralForm_nondegenerate`: if `k` has characteristic zero, `G` is locally of finite type and
  `D` is symmetric, nondegenerate and bracket invariant, then `toralForm p D` is nondegenerate.

## Proofs

*Bracket invariance.* Extend `D` to the form `D_A` over `A = k[ε]` with the same Gram matrix
(`Lie.formExtension`). For a connected reductive group over an infinite field, `D_A` is invariant
under `Ad(G(A))` (`Lie.formExtension_adjoint`). Apply this to the point `z ∈ G(k[ε])` and to the
images of `x` and `y` in `Lie(G)(k[ε])`. The first-order expansion `Ad(z) x = x + ε ⁅z, x⁆`
(`InvariantSecondForm.adjoint_firstOrder`) and the formula `D_A(x, y) = D(x, y)` on vectors
defined over `k` turn this invariance into
`D(x, y) + ε (D ⁅z, x⁆ y + D x ⁅z, y⁆) = D(x, y)`. The coefficient of `ε` gives the claim.

*Range.* The weight-zero space of `T` equals the tangent space of the image of the torus
(`Ngo.principalGrade_zero_eq_weightSpace`). Since the inclusion of the torus is a
monomorphism, that tangent space is the range of the differential of the inclusion
(`SubgroupFunctor.lie_eq_range`). Because the toral coordinates are bijective, this range is
the range of the toral embedding.

*Weyl invariance.* For a Weyl group element `w`, the Library theorem `weylGroup` (image of the
normalizer in the automorphisms of the character lattice) gives `n ∈ N_G(T)(k)` inducing `w` on
characters. By `Ngo.Chevalley.normalizer_action`, `Ad(n⁻¹)` maps the toral vector with
coordinates `U` to the toral vector with coordinates `U ∘ w`, and likewise for `V`. Invariance of
`D` under `Ad(n⁻¹)` gives the claim.

*Nondegeneracy.* As the form is symmetric, it suffices to show that `U` is zero if
`toralForm p D U V = 0` for all `V`. Let `x` be the toral embedding of `U`. It has weight zero.
The Lie algebra is the internal direct sum of the weight spaces of the split torus
(`isInternal_weightSpace_of_isSplitTorus`), so it suffices to show `D x y = 0` for every `y` of
weight `a`. If `a = 0`, then `y` is a toral vector by `range_toralEmbedding`, and `D x y = 0` by
hypothesis. If `a ≠ 0`, then `D x y = 0` because bracket-invariant forms pair weight spaces
`0` and `a` trivially unless `0 + a = 0` (`InvariantFormRoots.orth`). Nondegeneracy of `D`
gives `x = 0`, and injectivity of the toral embedding gives `U = 0`.

*Uniqueness from the toral part.* In characteristic zero, `eq_of_toralVector` compares two
symmetric adjoint-invariant forms agreeing on all pairs of toral vectors of the split pinning.
By `lie_invariant_of_adjoint`, their difference is bracket-invariant. Using
`range_toralEmbedding` and surjectivity of the toral coordinate map, the difference vanishes
on pairs in the zero weight space. `InvariantFormRoots.eq_zero_of_toral` then gives equality.
