# Proof that the derived stalks of the λ-adic realization vanish outside degree zero

`Langlands.Geometry.LambdaAdicRealization.stalkOffZeroStatement` proves the
Library proposition
`Langlands.Geometry.LambdaAdicRealization.StalkOffZeroStatement`, from
`Langlands.Geometry.LambdaAdicComparisonInputs`. Its type is exactly that
proposition, in the universe `u` of the statement.

## Statement proved

Take the setting of `LambdaAdicComparisonStatement`: a finite field `k` with
algebraic closure `Ω`, and a complete discrete valuation ring `𝒪` of
characteristic zero. Its residue field is finite of characteristic
`ℓ ≠ char k`, `K` is its fraction field, and `P` presents `𝒪` inside
`ℚ̄_ℓ`. Let `h : AmbientBounded P Ω`. Take a separated finite-type `Ω`-scheme
`X`, a geometric point `x : Spec Ω' ⟶ X` with `Ω'` separably closed of
characteristic different from `ℓ`, an integer `i ≠ 0` and a lisse reduction
system `S` on `X`. Then `(proEtaleStalk ℓ x i).obj ((realizationFunctor P X
(h X)).obj S)` is zero.

The proof uses neither the content of `h` nor that `S` is lisse. It shows
more generally, for every tower `M` of étale sheaves of `𝒪`-modules on any
scheme `X` (`isZero_gradedHom_leftDerivedUpperStar_ambient`): the graded piece
`gradedHom ℓ Ω' (-i)` of the derived pullback
`(upperStar (Profinite.padicAlgClRingObj ℓ) x).leftDerivedFunctor` of
`(ambientRealization P X).obj M` vanishes for `i ≠ 0`. By the definitions of
`proEtaleStalk` and `realizationFunctor`, the target is this object for
`M = S.obj`.

## The implemented proof

Write `Λ = Profinite.padicAlgClRingObj ℓ`, `F` for
`Mod.extendScalars (rationalizationMap P X)` and `G` for
`F.obj ((integralLimit P X).obj M)`.

1. `ambientRealizationIsoSingle P X M`, from
   `Langlands.Geometry.LambdaAdicRealizationDegreeZero`, identifies the
   realization with `G` placed in degree zero. This uses the exactness of
   `F`.
2. The functor `(upperStar Λ x).leftDerivedFunctor` sends this isomorphism to
   another. The package's `leftDerivedUpperStarSingleFunctorIso Λ x G 0`
   identifies the derived pullback of `G` in degree zero with the module
   `(upperStar Λ x).obj G` in degree zero. Call the composite `e`.
3. `isZero_gradedHom_of_subsingleton` reduces the vanishing of the graded
   piece of degree `-i` to the claim that morphisms from the unit module
   `𝟙_ (PointMod ℓ Ω')` in degree zero to the shift by `-(-i)` of the
   derived pullback form a subsingleton.
4. The unit module of the point is projective, because `Ω'` is separably
   closed (`ProEtale.CondensedRing.projective_tensorUnit_pointMod`). So
   `DerivedCategory.subsingleton_singleFunctor_hom_shift` shows that
   morphisms from it in degree zero to `(upperStar Λ x).obj G` in degree zero,
   shifted by the nonzero integer `-(-i)`, form a subsingleton.
   `Iso.homCongr` along the shift of `e` transports this to the claim of step
   3.

The final theorem introduces the binders of `StalkOffZeroStatement` and
applies the general lemma to the scheme `X.base.left` and the tower `S.obj`.

## Mathematical origin

In Bhatt and Scholze, *The pro-étale topology for schemes*, §6.8
(`bhatt-scholze-2015-proetale-topology`), the rationalization of a lisse
\(\mathcal O_E\)-sheaf is a lisse sheaf (Definition 6.8.3, Proposition
6.8.4(4)). A sheaf placed in degree zero has stalks only in degree zero. The
formal proof follows this route. The realization is a sheaf in degree zero
for any tower, by the exactness of the coefficient change (see
`Langlands.Geometry.LambdaAdicRealizationDegreeZero`). Pullback to a
geometric point is exact.
