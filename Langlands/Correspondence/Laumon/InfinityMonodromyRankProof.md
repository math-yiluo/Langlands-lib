# Proof that the local monodromy at `∞` has the generic rank

Module `Langlands.Correspondence.Laumon.InfinityMonodromyRankProof`, namespace
`Langlands.Henniart.Laumon`. The theorem `infinityMonodromyRank` proves
`InfinityMonodromyRankStatement` (module `Langlands.Correspondence.Laumon.FourierRankComparisons`)
at its universe parameter. Fix a finite field `k`, a prime `ℓ` different from the characteristic
of `k`, a bounded constructible complex `K ∈ Dᵇc(A)⟦ℚ̄_ℓ⟧` on the affine line
`A = (fourierLine k).left`, and an integer `n`. Then

`finrank (infinityMonodromy k ℓ K n) = finrank (genericStalk ℓ A (curveCohomologySheaf ℓ A K n))`:

the local monodromy `(𝓗ⁿK)_{η_∞}` at `∞` has the dimension of the generic stalk of `𝓗ⁿK`
(Laumon 1987, (2.1.1), p. 151, and (2.1.2.1), p. 152).

## Proof

Write `𝓗ⁿK = curveCohomologySheaf ℓ A K n`, let `η_∞ = puncturedEnd k .infinity =
Spec (endField k)` be the punctured henselian trait at `∞`, and let
`a = fieldGeometricPoint (endField k) (endGenericClosure k)` be its geometric point.

1. **The monodromy is a geometric stalk.** By `infinityEndLisse` (module
   `Langlands.Correspondence.Laumon.InfinityEndLisseProof`) the sheaf
   `infinityEndSheaf k ℓ K n`, the pullback of `𝓗ⁿK` along `puncturedEndToLine k .infinity`, is
   lisse. So the first branch of the `if` in `infinityMonodromy` is taken (`dite_eq_left`). That
   branch is the monodromy representation `fieldMonodromyRepresentation` restricted along
   `completionRestriction k`. Restriction keeps the underlying space. That space,
   `ProEtale.LisseMonodromy.StalkSpace a`, is by definition the geometric stalk of
   `infinityEndSheaf k ℓ K n` at `a`. So the two dimensions agree by `rfl`.
2. **Moving to `A`.** `finrank_geometricStalkFunctor_comp` (module
   `Langlands.Correspondence.Laumon.LisseStalkDimension`) identifies that dimension with the
   dimension of the geometric stalk of `𝓗ⁿK` at the geometric point
   `a ≫ puncturedEndToLine k .infinity` of `A`. The lemma is used with target scheme
   `(fourierLine k).left`, the scheme on which `𝓗ⁿK` lives; `affineLine k` is the same scheme by
   unfolding `fourierLine`.
3. **The generic stalk.** `genericStalk_finrank_eq` (same module) rewrites the generic stalk as
   the geometric stalk of `𝓗ⁿK` at `genericGeometricPoint A`. That point lies over the generic
   point of `A` (`genericGeometricPoint_base`).
4. **Both points lie over the generic point.** `puncturedEndToLine_base` (module
   `Langlands.Correspondence.Laumon.PuncturedEndGenericPoint`) shows that
   `a ≫ puncturedEndToLine k .infinity` also lies over the generic point of `A`. At `∞` the
   affine coordinate `x` of `A` pulls back to `t⁻¹` (`endLineCoordinate k .infinity`), where `t`
   is the uniformizer `endUniformizer k .infinity`. Since `t⁻¹` is transcendental over `k`, the
   ring map `k[x] → endField k` is injective.
5. **Conclusion.** `A` is noetherian (weil-conjectures' `AlgebraicGeometry.isNoetherian_left`
   applied to `fourierLine k`). So
   `finrank_geometricStalkFunctor_curveCohomologySheaf_eq_of_base_eq` (module
   `Langlands.Correspondence.Laumon.GeometricStalkResidueField`) applies: the geometric stalks
   of `𝓗ⁿK` at two geometric points over the same point have the same dimension.

The proof calls `infinityEndLisse` under the hypotheses of the target statement. Its type
requires `Fintype k` and `Fact (ringChar k ≠ ℓ)`, and the proof supplies both by instance
inference. The other steps need neither hypothesis. The proof of `infinityEndLisse`, which applies
`isAdicLisseSheaf_upperStar_curveCohomologySheaf_of_isField` to the spectrum of a field, holds for
every field and every prime (see `InfinityEndLisseProof.md`). The proof uses no statement of the
Library without proof: the only Library inputs are the theorems named above.

## Axioms

`#print axioms infinityMonodromyRank` reports `[propext, Classical.choice, Quot.sound]`.
