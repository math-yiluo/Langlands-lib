# Proof that the compactly supported cohomology of the λ-adic realization vanishes in negative degrees

`Langlands.Geometry.LambdaAdicRealization.cohomologyNegativeStatement` proves
the Library proposition
`Langlands.Geometry.LambdaAdicRealization.CohomologyNegativeStatement`, from
`Langlands.Geometry.LambdaAdicComparisonInputs`. Its type is exactly that
proposition, in the universe `u` of the statement.

## Statement proved

Take the setting of `LambdaAdicComparisonStatement`: a finite field `k` with
algebraic closure `Ω`, and a complete discrete valuation ring `𝒪` of
characteristic zero. Its residue field is finite of characteristic
`ℓ ≠ char k`, `K` is its fraction field, and `P` presents `𝒪` inside
`ℚ̄_ℓ`. Let `h : AmbientBounded P Ω`. Take a separated finite-type `Ω`-scheme
`X` that is proper over `Ω`, a lisse reduction system `S` on `X` and an
integer `i < 0`. Then `(proEtaleCohomology ℓ X i).obj ((realizationFunctor P
X (h X)).obj S)` is zero.

The proof does not use that `X` is proper, that `S` is lisse, or the content
of `h` beyond forming the realization.

## The implemented proof

Write `Λ = Profinite.padicAlgClRingObj ℓ` and `f = toPoint X.base`, the
structure morphism to the point `Spec Ω`. By definition,
`proEtaleCohomology ℓ X i` applies the derived lower shriek
`boundedConstructibleLowerShriek ℓ f` on bounded constructible complexes and
then the graded piece `gradedHom ℓ Ω (-i)` on the point.

1. **Reduction to a module in degree zero**
   (`isZero_proEtaleCohomology_realization`). `f` has a compactification
   (`HasCompactification.of_over`). The package's
   `boundedConstructibleLowerShriekCompatibility ℓ f` identifies the lower
   shriek of the realization, viewed in the ambient derived category, with
   `rightDerivedLowerShriek Λ f.left` applied to
   `(ambientRealization P X.base.left).obj S.obj`. Composing with the image of
   `ambientRealizationIsoSingle` (from
   `Langlands.Geometry.LambdaAdicRealizationDegreeZero`) gives
   `rightDerivedLowerShriek Λ f.left` of a module `G` in degree zero. By
   definition this is `rightDerivedLowerShriekOfCompactification Λ c` for the
   chosen compactification `c`. Vanishing transfers along the image of this
   isomorphism under `gradedHom ℓ Ω (-i)`.
2. **The general vanishing** (`isZero_gradedHom_lowerShriek_single`). Take a
   compactification `c` of a morphism `f : Z ⟶ Spec k`, with `k` separably
   closed of characteristic different from `ℓ`. Take a module `G` over the
   rational coefficients on `Z` and `i < 0`. The functor
   `rightDerivedLowerShriekOfCompactification Λ c` is the termwise functor of
   the exact extension by zero `openImmersionLowerShriek Λ c.i`, followed by
   the total right derived functor of `lowerStar Λ c.g`.
   - `Functor.mapDerivedCategorySingleFunctor 0` identifies the first step
     applied to `G` in degree zero with the extension by zero of `G` in degree
     zero. So the object is isomorphic to `K`, the right derived pushforward
     of a module in degree zero.
   - `K` has no homology below degree zero, by the package's
     `Functor.isGE_rightDerivedFunctor_obj`. In particular its homology in
     degree `-(-i) = i < 0` is zero (`DerivedCategory.isZero_of_isGE`).
   - The unit module `𝟙_ (PointMod ℓ k)` is projective
     (`ProEtale.CondensedRing.projective_tensorUnit_pointMod`). The package's
     `DerivedCategory.subsingleton_singleFunctor_hom_shift_iff_of_projective`
     identifies morphisms from it in degree zero to `K⟦-(-i)⟧` with morphisms
     from it to the homology of `K` in degree `-(-i)`. These form a
     subsingleton because that homology is zero.
   - `isZero_gradedHom_of_subsingleton` and `Iso.homCongr` along the shift of
     the isomorphism with `K` conclude.

The final theorem introduces the binders of `CohomologyNegativeStatement`. It
forms the instances `Fact (ringChar Ω).Prime` and `Fact (ringChar Ω ≠ ℓ)` as
in the statement, and obtains `IsSepClosed Ω` from `IsAlgClosure k Ω` through
`IsAlgClosed Ω`. It then applies step 1.

## Mathematical origin

In Bhatt and Scholze, *The pro-étale topology for schemes*, §6.8
(`bhatt-scholze-2015-proetale-topology`), the rationalization of a lisse
\(\mathcal O_E\)-sheaf is a lisse sheaf in degree zero (Definition 6.8.3,
Proposition 6.8.4(4)). Compactly supported cohomology
\(R\Gamma_c = R\bar f_*\circ j_!\), for a compactification
\(X \xrightarrow{j} \bar X \xrightarrow{\bar f} \operatorname{Spec}\Omega\),
is the composite of an exact functor and a right derived functor. So it has
no cohomology in negative degrees on a sheaf. The formal proof follows this
route. The realization is a sheaf in degree zero for any tower, by the
exactness of the coefficient change (see
`Langlands.Geometry.LambdaAdicRealizationDegreeZero`).
