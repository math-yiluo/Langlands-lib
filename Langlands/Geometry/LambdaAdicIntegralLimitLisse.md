# Local freeness of the integral limit of a lisse reduction system

The module `Langlands.Geometry.LambdaAdicIntegralLimitLisse` proves that the integral limit of
a lisse reduction system is a locally free module over the condensed coefficient ring. All
declarations are in the namespace `Langlands.Geometry.LambdaAdicRealization`.

## Setting

Let \(\mathcal O\) be a characteristic-zero discrete valuation ring whose residue field has
characteristic \(\ell\), with a coefficient presentation `P : CoefficientPresentation ℓ 𝒪 K`.
For a scheme \(X\) and a tower \(S : \mathbb N^{op} \to\) `ModuleSheaf X 𝒪` of étale sheaves of
\(\mathcal O\)-modules, `integralLimit P X` (module `Langlands.Geometry.LambdaAdicRealization`)
sends \(S\) to the inverse limit of its levels `integralLevel P X`. Each level sheaf is carried
to the pro-étale site and extended to the condensed integral ring `integralRing P X`
(\(\mathcal O_{E,X}\) with \(E\) = `P.stage`). This limit is \(\lim_n \nu^* S_n \otimes \mathcal O_E\)
in the notation of Bhatt and Scholze.

## Declarations

- `integralLevel_eq_proEtaleIntegralExtension P X`: `integralLevel P X` is, by definition, the
  universe lift `sheafLift 𝒪 X`, followed by the comparison `ProEtale.comparisonUpperStar` from
  the étale to the pro-étale site and by `proEtaleIntegralExtension P X` (module
  `Langlands.Geometry.LambdaAdicStandardTowerLimit`). The proof is `rfl`.
- `isFree_upperStar_integralLimit P hℓ g r S τ`: let `g : Z ⟶ X` be weakly étale and `τ` an
  isomorphism from the tower `S`, lifted, carried to the pro-étale site and pulled back along
  `g`, onto the standard tower `liftedQuotientTower 𝒪 Z r` of constant sheaves
  \((\mathcal O/\mathfrak m^{n+1})^r\). Then the pullback of the integral limit of `S` along `g`
  (`ProEtale.CondensedRing.upperStar`) is a free module object (`Mod.IsFree`).
- `isLocallyFree_integralLimit_of_isLisseReductionSystem P hℓ hS`: if
  `hS : IsLisseReductionSystem S`, then `(integralLimit P X).obj S` is locally free
  (`ProEtale.IsLocallyFree`). Here `hℓ : ℓ = ringChar (ResidueField 𝒪)`.

## Proofs

**Freeness on a chart.** Pullback of module objects along a weakly étale morphism preserves
limits of every shape, in particular those indexed by \(\mathbb N^{op}\) (the instance
`ProEtale.CondensedRing.preservesLimitsOfShape_upperStar_of_weaklyEtale` of the
`weil-conjectures` package). So `preservesLimitIso` identifies the pullback of the limit with
the limit of the pulled-back tower. Level by level, pullback commutes with the
integral extension (`proEtaleIntegralExtensionUpperStarIso`, module
`Langlands.Geometry.LambdaAdicIntegralExtensionPullback`). Whiskering `τ` then identifies the
pulled-back tower with `liftedQuotientTower 𝒪 Z r ⋙ proEtaleIntegralExtension P Z`. The limit of
that tower is finite free by `isFree_limit_liftedQuotientTower`, and its free presentation
transfers along the composite isomorphism.

**Local freeness.** `exists_lisseChart_towerCover hS` (module
`Langlands.Geometry.LambdaAdicLisseChartTowers`) gives a pro-étale cover `C` of `X` and, for each
member `C.f i`, a rank `r` and an isomorphism `τ` as above. The members of a pro-étale cover are
weakly étale (`Scheme.proetalePrecoverage_le_precoverage_weaklyEtale`), so the chart step
applies. `ProEtale.CondensedRing.isFree_mapMod_iff` converts freeness of the pullback into the
form required by the definition of `ProEtale.IsLocallyFree`, which asks for a pro-étale cover on
whose members the pulled-back module is free.

The module `Langlands.Geometry.LambdaAdicAmbientBounded` proves the same local freeness, by the
same route, as a private lemma for its bounded constructibility theorem `ambientBounded`. This
module states it as a public theorem.

## Mathematical origin

Bhatt and Scholze, *The pro-étale topology for schemes*
(`bhatt-scholze-2015-proetale-topology`), Lemma 6.8.2(1) identifies \(\mathcal O_{E,X}\) with
\(\lim_n \mathcal O_E/\ell^n\) on \(X_{\text{proét}}\). Proposition 6.8.4(1) says that
\(M \mapsto (M/\mathfrak m^n)_n\) is an equivalence from lisse \(\mathcal O_{E,X}\)-modules to
compatible systems of lisse étale sheaves of \(\mathcal O_E/\mathfrak m^n\)-modules, with inverse
the inverse limit. This module proves the part of that statement used for realizations: the
inverse limit of a lisse reduction system is locally free.
[The pro-étale topology for schemes](https://arxiv.org/abs/1309.1198v2)
