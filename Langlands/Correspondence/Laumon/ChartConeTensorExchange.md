# Exchange of the tensor comparisons of the cone triangles of the pro-étale specialization unit

Module `Langlands.Correspondence.Laumon.ChartConeTensorExchange`, namespace
`Langlands.Henniart.Laumon`. It imports
`Langlands.CategoryTheory.DerivedUnitConeTensorExchange`,
`Langlands.Correspondence.Laumon.ChartConeChange`,
`Langlands.Correspondence.Laumon.ChartConeTensor` and
`Langlands.Tactic.KernelCongr`.

For a coefficient ring object `Λ` on profinite sets, `(f)^*⟦Λ⟧` is the
pullback of `Λ`-module objects on the pro-étale sites along a morphism of
schemes `f`, and `L((f)^*⟦Λ⟧)` its left derived functor. For a specialization
square `i : S ⟶ T`, `j : G ⟶ T`, the derived cone triangle of
`genUnit Λ i j` (the unit of `j^* ⊣ j_*` followed by `i^*`) has third vertex
the cone of specialization, and `unitConeTensorHom` (module
`Langlands.CategoryTheory.DerivedUnitConeTensor`) compares it with tensor
products; `chartConeTensorHom` (module
`Langlands.Correspondence.Laumon.ChartConeTensor`) is its specialization to
the strict chart. A morphism of specialization squares consists of
`fT : T₂ ⟶ T₁` (weakly étale), `fS : S₂ ⟶ S₁`, `fG : G₂ ⟶ G₁` with commutative
squares `sqi : CommSq i₂ fS fT i₁` and `sqj : CommSq fG j₂ j₁ fT`; the
Library's `genMapExchange` (module `ChartConeMapExchange`) is the exchange of
the cone triangles of `genUnit` along it.

* `isDegreewiseTensorator_upperStar Λ f`: the tensorator of the pullback of
  module objects, extended to cochain complexes, is built degreewise from the
  tensorator of the pullback (`IsDegreewiseTensorator`, module
  `DerivedUnitConeTensorExchange`).
* `upperStarCongr_trans_tensor`: a comparison `G₁ ≅ h₁^* = h₂^* ≅ G₂` of lax
  monoidal functors, built from isomorphisms `c₁ : h₁^* ≅ G₁`,
  `c₂ : h₂^* ≅ G₂` compatible with the tensorators and an equality
  `h₁ = h₂`, is compatible with the tensorators.
* `upperStarSquareComparison_hom_app_tensor Λ sq A B`: the comparison
  `g^* ⋙ f'^* ≅ f^* ⋙ g'^*` of a commutative square of schemes
  (`upperStarSquareComparison`) is compatible with the tensorators of the
  composite pullbacks.
* `genMapExchange_tensor_hom₃_unfolded Λ i₁ j₁ i₂ j₂ sqi sqj X Y`: on third
  vertices, the exchange (written out as `derivedConeTriangleExchange` of the
  two `genUnit`s, as in the definition of `genMapExchange`) carries the tensor
  comparison of the first square at `(X, Y)` to that of the second square at
  `(Lf_T^* X, Lf_T^* Y)`:

  `μ_{Lf_S^*} ≫ Lf_S^*(d₁(X, Y)₃) ≫ ex(X ⊗ Y)₃
    = (ex(X)₃ ⊗ c(Y)) ≫ d₂(Lf_T^* X, Lf_T^* Y)₃ ≫ T₂(μ_{Lf_T^*}(X, Y))₃`,

  where `dₖ = unitConeTensorHom` of the `k`-th square, `ex` the exchange,
  `c = pullbackSquareComparison Λ sqi` (the comparison
  `Lf_S^* Li₁^* ≅ Li₂^* Lf_T^*`) and `T₂` the derived cone triangle of the
  second square.

These are internal comparison lemmas, used to show that the twist of
vanishing cycles by complexes from the base commutes with the arithmetic
action (module `Langlands.Correspondence.Laumon.ChartConeGaloisTensor`).

## Proof

`isDegreewiseTensorator_upperStar` is the weil-conjectures lemma
`Functor.ιTensorObj_mapCochainComplexμIso_hom_f` for the pullback.

`upperStarCongr_trans_tensor`: after `subst` of `h₁ = h₂` the comparison is
`c₁⁻¹ ≫ c₂`; cancel `c₁ ⊗ c₁` on the left and use the compatibilities of `c₁`
and `c₂` with the tensorators.

`upperStarSquareComparison_hom_app_tensor`: `upperStarSquareComparison Λ sq`
is by definition `(upperStarComp Λ f' g)⁻¹ ≪≫ eqToIso p ≪≫ upperStarComp Λ g' f`
for an equality `p` of pullback functors coming from `sq.w`. The
weil-conjectures lemma `upperStarComp_hom_app_tensor_μ` gives the compatibility of the two
composition isomorphisms with the tensorators, and `upperStarCongr_trans_tensor`
combines them (`Functor.LaxMonoidal.comp_μ` unfolds the tensorators of the
composites).

`genMapExchange_tensor_hom₃_unfolded` applies the general exchange lemma
`unitConeTensorHom_exchange_hom₃` (module `DerivedUnitConeTensorExchange`) to
the adjunctions `upperStarLowerStarAdjunction Λ j₁`, `… j₂`, the square
comparisons of `sqi` and `sqj` and the derived-functor identifications
`upperStarQIso`. Its hypotheses are discharged as follows: degreewise
tensorators by `isDegreewiseTensorator_upperStar`; monoidality of the square
comparisons by `upperStarSquareComparison_hom_app_tensor` (for `sqj` through
`upperStarSquareComparison_flip_hom`); monoidality of the identifications of
`Lf_S^*` and `Lf_T^*` by `objQIso_tensor_of_laxSquare` with
`leftDerivedUpperStarTensor_laxSquare`; preservation of K-flat complexes by the weil-conjectures lemma
`kFlat_upperStar_mapHomologicalComplex_obj`; and the compatibility of the
first components with `pullbackSquareComparison` by
`fstRealization_upperStarSquareComparison`. The lemmas whose statements are
written with other instance paths are applied with `kexact` (module
`Langlands.Tactic.KernelCongr`).
