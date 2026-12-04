# Regular centralizers and Frobenius descent at a split chart

This module collects algebraic facts used by `KottwitzSplitChartCentralizer`.
That module compares the centralizer of a regular semisimple element of a
unitary similitude group over `ℚ_p` with the Frobenius twisted centralizer of
an element of the group over an unramified extension `L`. The facts here are
elementary. Their statements do not mention charts or test data.

## Commutants of a regular matrix

Let `F` be a field and `a` an `m × m` matrix over `F` whose characteristic
polynomial is separable.

- `commute_of_separable_charpoly_of_isAlgClosed`: over an algebraically
  closed field, two matrices that commute with `a` commute with each other.
  The endomorphism of `a` is semisimple
  (`Module.End.isSemisimple_of_squarefree_aeval_eq_zero`, since
  the characteristic polynomial is squarefree and kills `a`). Each eigenspace has
  dimension at most one, since the dimension is at most the root multiplicity.
  Two operators commuting with `a` preserve each eigenspace, so they act on
  it by scalars and commute there. The eigenspaces span the whole space.
- `commute_of_separable_charpoly`: the same over any field, by passing to
  the algebraic closure (`Matrix.charpoly_map` keeps separability).
- `commute_of_commute_map_of_separable`: let `C` be a commutative
  `F`-algebra. Two matrices `b, b'` over `C` that commute with the image
  `a.map (algebraMap F C)` commute with each other. Identify matrices over
  `C` with `C ⊗[F] M_m(F)` (`matrixEquivTensor`). Commuting with `a` is the
  kernel of the commutator map `y ↦ y a - a y` (`commutatorMap`,
  `lTensor_commutatorMap`). Since `C` is flat over `F`, the kernel of its
  base change is the base change of its kernel
  (`Module.Flat.ker_lTensor_eq`). So `b` and `b'` lie in the image of
  `C ⊗[F] Z(a)`, where `Z(a)` is the commutant of `a` over `F`. This
  commutant is commutative by the previous item, so its base change is
  commutative too (`commute_of_mem_range_lTensor`).

## Fixed points under a flat base change

Let `F` be a field, `L` and `R` commutative `F`-algebras, and `φ` an
`F`-algebra endomorphism of `L`.

- `rTensor_mem_range_of_fixed`: over any commutative ring `k`, let
  `ι : N → P` and `Φ : P → P` be linear maps such that every fixed point of
  `Φ` lies in the range of `ι`. Then, for a flat module `M`, every fixed
  point of `Φ ⊗ M` lies in the range of `ι ⊗ M`. The fixed points of `Φ`
  are the kernel of `Φ - id`. Flatness carries the exact sequence
  `ker(Φ - id) → P → P` to `M`.
- `tensorProductMap_id_eq_rTensor`: `Algebra.TensorProduct.map f id` is
  `f ⊗ R` as a linear map.
- `tensorProductMap_id_injective`: if `f : L → L'` is injective, so is
  `f ⊗ id_R`. Every `F`-module is flat.
- `tensorProductMap_fixed_mem_range`: if the fixed points of `φ` on `L`
  are the scalars `F`, then every fixed point of `φ ⊗ id` on `L ⊗[F] R` is
  in the image of `F ⊗[F] R`.

## Ordered norms

For a group `G` with an endomorphism `τ`, `iteratedNorm τ l u` is the
ordered product `u · τ(u) ⋯ τ^{l-1}(u)`. When `τ` is the Frobenius twist of a
test datum, this is the norm `TestDatum.norm`.

- `iteratedNorm_succ`: `N_{l+1}(u) = N_l(u) · τ^l(u)`.
- `iteratedNorm_twistedConj`: twisted conjugation conjugates the norm,
  `N_l(t⁻¹ u τ(t)) = t⁻¹ N_l(u) τ^l(t)`.
- `inv_mul_iteratedNorm_mul`: if `τ^l(u) = u`, then
  `u⁻¹ N_l(u) u = τ(N_l(u))`.

For a cyclic extension `E/F` with generator `σ`, Arthur and Clozel, *Simple
Algebras, Base Change, and the Advanced Theory of the Trace Formula*
(1989), Chapter 1, §1 (printed p. 3), define the norm
`Nx = x x^σ ⋯ x^{σ^{l-1}}`. The proof of their Lemma 1.1 uses
`(Nx)^σ = x⁻¹ (Nx) x`, which is `inv_mul_iteratedNorm_mul`. The module proves
these identities for any group endomorphism, by induction on `l`.

## Descent of similitude points

Let `σ` be an involution of a `ℚ`-algebra `A`, and let `S` and `T` be
commutative `ℚ`-algebras. `σ.Points S` is the group of similitudes
`(g, μ)` with `g ∈ (S ⊗[ℚ] A)ˣ`, `μ ∈ Sˣ` and `g σ(g) = μ`.

- `AlgebraInvolution.changeCoefficients_eq_rTensor` and
  `changeCoefficients_injective`: change of coefficients along an injective
  `f : S → T` is injective on `S ⊗[ℚ] A`, since `A` is flat over `ℚ`.
- `AlgebraInvolution.pointsMap_injective`: hence `σ.pointsMap f` is
  injective.
- `AlgebraInvolution.exists_pointsMap_eq_of_fixed`: let `ι : S → T` be
  injective, and let every fixed point of an endomorphism `Φ` of `T` lie in
  the range of `ι`. Then every point over `T` fixed by `σ.pointsMap Φ` is the
  image under `ι` of a point over `S`. The unit, its inverse, the
  multiplier and its inverse are each fixed by `Φ`, so each descends by
  `rTensor_mem_range_of_fixed`. The descended elements are inverse to each
  other and satisfy the similitude equation, because both facts hold after
  applying the injective map `ι`.
