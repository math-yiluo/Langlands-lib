# Frobenius on constant coefficients and pro-étale cohomology of `C(-, A)`

The module `Langlands.Geometry.EtaleConstantFrobeniusComparison` compares, for
constant coefficients, the Library's étale cohomology pullbacks with
coefficients (`cohomologyPullbackWithCoefficients`) to weil-conjectures'
pullback `continuousSheafHPullback` on the pro-étale cohomology of the sheaf
`C(-, A)` of continuous maps to a discrete abelian group `A`. Its main
application is to the Frobenius operator of the geometric fibre of a scheme
over a finite field: through an injective additive map, this operator on
`Hᵠ(X̄_ét, pr^* G)` for `G ≅ M_{X₀}` becomes an iterate of the pro-étale
pullback along weil-conjectures' geometric Galois Frobenius. The module is internal and
asserts no result from the literature. It is a step towards the purity of the
cohomology with constant coefficients of a smooth proper scheme over a finite
field (Deligne, *La conjecture de Weil. II*, Corollaire 3.3.9), where the
eigenvalues of Frobenius are controlled in the pro-étale cohomology of
weil-conjectures.

Notation: `R : Type u` is a commutative ring, `M` an `R`-module
(`ModuleCat R`), `R_Y = unitSheaf Y R` and `M_Y` the constant étale sheaves of
`R`-modules on a scheme `Y` (`constantSheaf Y.smallEtaleTopology (ModuleCat R)`),
`g^*` the Library's inverse image `inverseImage g R` and `Hᵠ(Y, -)` the
Library's `cohomology Y R q`. `iICI g = inverseImageConstantIso g R` is the
Library's identification `g^* M_Y ≅ M_Z` for `g : Z ⟶ Y`, and
`constantPoint Y M m : R_Y ⟶ M_Y` the morphism attached to `m : M`. The maps
`cohomologyExtIso`, `extToContinuousH`, `unitPullback` come from the modules
`Langlands.Geometry.EtaleCohomologyExt`,
`Langlands.Geometry.EtaleProEtaleConstantComparison` and
`Langlands.Geometry.EtaleConstantUnitPullback`. All declarations are in the
namespace `Langlands.Geometry.EtaleConstantFrobeniusComparison`.

## Constant sheaves under inverse image

- `unitPullback_comp_inverseImageConstantIso`: for `g : Z ⟶ Y`, the comparison
  `unitPullback g R : R_Z ⟶ g^* R_Y` followed by `iICI g` at `R` is the
  identity of `R_Z`. Proof: both sides correspond under the adjunction
  `sectionsAdj Z R` to the same global section; the Library's
  `unit_sectionsPullback_inverseImageConstantIso` computes it.
- `unitPullback_comp_constantPoint_inverseImageConstantIso`: `iICI g` is
  normalized on points: `unitPullback g R ≫ g^*(constantPoint Y M m) ≫
  (iICI g).hom.app M = constantPoint Z M m`. Proof: naturality of `iICI g` along
  the linear map `R → M`, `1 ↦ m`, and the previous item.
- `projectionInverseImageIso_inverseImageConstantIso`: for a commuting triangle
  `e : g ≫ p = q`, the Library's comparison `projectionInverseImageIso R p q g e`
  at `M_X`, followed by `iICI q`, equals `g^*(iICI p) ≫ iICI g`. Proof: after
  substituting `q = g ≫ p`, this is the Library's
  `inverseImageConstantIso_comp`.
- `cohomologyPullbackWithCoefficients_projection_inverseImageConstantIso`: for
  an endomorphism `t` of `Y` over `p : Y ⟶ X` (`t ≫ p = p`), the cohomology
  pullback along `t` with the projection coefficient on `p^* M_X` corresponds
  under `Hᵠ(iICI p) : Hᵠ(Y, p^* M_X) ≅ Hᵠ(Y, M_Y)` to the cohomology pullback
  along `t` with the coefficient `iICI t`. Proof: the previous item and
  naturality of `cohomologyPullback t R q`.
- `cohomologyPullbackWithCoefficients_naturality`: for an endomorphism `t` of
  `Y`, maps of sheaves `β : F₁ ⟶ F₂`, `β' : F₁' ⟶ F₂'` and coefficient maps
  `ψᵢ : t^* Fᵢ ⟶ Fᵢ'` with `t^* β ≫ ψ₂ = ψ₁ ≫ β'`, the cohomology pullbacks with
  coefficients `ψ₁` and `ψ₂` are intertwined by `Hᵠ(β)` and `Hᵠ(β')`. Proof:
  naturality of `cohomologyPullback t R q` along `β`.
- `cohomologyPullbackWithCoefficients_inverseImageConstantIso_comp`: for
  `g : Z ⟶ Y` and `g' : V ⟶ Z`, the cohomology pullback along `g` with the
  coefficient `iICI g`, followed by the one along `g'` with `iICI g'`, is the
  cohomology pullback along `g' ≫ g` with `iICI (g' ≫ g)`. Proof: the Library's
  `cohomologyPullback_comp` and `inverseImageConstantIso_comp`, and naturality
  of `cohomologyPullback g' R q`.
- `cohomologyPullbackWithCoefficients_inverseImageConstantIso_pow`: for an
  automorphism `γ` of `Y`, the cohomology pullback along `γ^(j+1)` with the
  coefficient `iICI` is the `(j+1)`-st iterate of the one along `γ`. Proof:
  induction on `j` with the previous item (`(γ * γ').hom = γ'.hom ≫ γ.hom` in
  `Aut Y`).

## Comparison with pro-étale cohomology

Here `A` is an abelian group in `Type` with the discrete topology,
`ε : M ≃+ A` an additive identification and `e : Y' ≅ Y` an isomorphism of
schemes. The statements in this section hold for arbitrary instances
`HasDerivedCategory` on `ModuleSheaf Y R`, `ModuleSheaf Y' R` and
`ModuleCat R`.

- `extToContinuousH_cohomologyPullbackWithCoefficients`: for a coefficient map
  `ψ : e^* M_Y ⟶ M_{Y'}` normalized on points
  (`unitPullback e.hom R ≫ e^*(constantPoint Y M m) ≫ ψ = constantPoint Y' M m`
  for every `m`), the cohomology pullback `Hᵠ(Y, M_Y) ⟶ Hᵠ(Y', M_{Y'})` along
  `e` with coefficients `ψ`, read through `cohomologyExtIso` and
  `extToContinuousH`, is weil-conjectures' `continuousSheafHPullback e A q`.
  Proof: `cohomologyExtIso_naturality` turns the coefficient map into
  composition with the `Ext⁰` class of `ψ`; `cohomologyExtIso_cohomologyPullback`
  computes the cohomology pullback on `Ext` classes, and
  `extToContinuousH_pullback` compares with the pro-étale pullback.
- `extToContinuousH_cohomologyPullbackWithCoefficients_inverseImageConstantIso`:
  the same for the coefficient map `iICI e.hom`, which is normalized on points
  by `unitPullback_comp_constantPoint_inverseImageConstantIso`.
- `constantToContinuousH Y M ε q`: the additive map
  `Hᵠ(Y, M_Y) → Hᵠ(Y_proét, C(-, A))`, `y ↦ extToContinuousH (cohomologyExtIso y)`
  (`constantToContinuousH_apply`).
- `injective_constantToContinuousH`: for `Y` quasi-compact and
  quasi-separated, `constantToContinuousH Y M ε q` is injective. Proof:
  `cohomologyExtIso` is an isomorphism and `extToContinuousH` is bijective
  (`bijective_extToContinuousH`).

## The Frobenius of the geometric fibre

Here `k` is a finite field, `f₀ : X₀ ⟶ Spec k` a scheme over `k`, and `X̄`,
`pr : X̄ ⟶ X₀`, `Φ₀` and `Φ` are weil-conjectures' geometric fibre
`f₀.geometricFiber` (the base change of `X₀` to the algebraic closure of `k`),
its projection `f₀.geometricFiberProj`, the model Frobenius
`f₀.modelFrobenius` of `X₀` and the Frobenius `f₀.geometricFiberFrobenius` of
`X̄` (which is `Φ₀ × 𝟙`). `γ = f₀.geometricGaloisFrobenius` is weil-conjectures'
geometric Galois Frobenius, an automorphism of `X̄` over `X₀`. The integer
`frobeniusExponent k` is the exponent `e` with `|k| = pᵉ`, `p` the
characteristic of `k`.

- `modelFrobenius_pow_eq_iterateFrobenius`: `Φ₀ʲ` is the absolute Frobenius
  `X₀.iterateFrobenius` of exponent `e·j`, i.e. the `|k|ʲ`-power Frobenius.
  Proof: induction on `j` with `Scheme.iterateFrobenius_zero` and
  `Scheme.iterateFrobenius_add`.
- `fibreFrobeniusPow f₀ j`: the endomorphism `Φʲ` of `X̄`.
- `fibreFrobeniusPow_comp_geometricFiberProj`: `Φʲ ≫ pr = pr ≫ Φ₀ʲ`, the
  hypothesis on a lift of the `j`-th power of Frobenius in the Library's
  `frobeniusCoefficient`. Proof: induction on `j` with weil-conjectures'
  `geometricFiberFrobenius_comp_geometricFiberProj`.
- `fibreFrobeniusPow_comp_geometricFiberToAlgebraicClosure`: `Φʲ` is a morphism
  over the algebraic closure of `k`. Proof: induction on `j` with
  weil-conjectures' `geometricFiberFrobenius_comp_geometricFiberToAlgebraicClosure`.
- `geometricGaloisFrobenius_pow_hom_comp_iterateFrobenius`: `Φʲ` is `γʲ`
  followed by the absolute Frobenius of `X̄` of exponent `e·j`. Proof:
  weil-conjectures' `iterateFrobenius_geometricFiber_mul_eq'`.
- `cohomologyPullbackWithCoefficients_frobeniusCoefficient`: for a sheaf `G`
  on `X₀`, the cohomology pullback along `Φʲ` with the coefficient
  `frobeniusCoefficient f₀ pr Φʲ j` at `G` equals the cohomology pullback along
  `γʲ` with the projection coefficient
  `projectionInverseImageIso R pr pr γʲ` at `G`. Proof: the Library's
  `cohomologyPullbackWithCoefficients_frobeniusFromBase`, which expresses the
  Frobenius operator of a lift of an absolute Frobenius through the morphism
  `γʲ` of the previous item.
- `frobeniusCoefficient_comp_cohomology_map`: for `α : G ⟶ M_{X₀}` and
  `β = pr^* α ≫ iICI pr : pr^* G ⟶ M_{X̄}`, the Frobenius operator on
  `Hᵠ(X̄, pr^* G)` (the cohomology pullback along `Φʲ` with the coefficient
  `frobeniusCoefficient`) followed by `Hᵠ(β)` is `Hᵠ(β)` followed by the
  cohomology pullback along `γʲ` with the coefficient `iICI γʲ`. Proof: the
  previous item, `cohomologyPullbackWithCoefficients_naturality` with the
  naturality of `projectionInverseImageIso` along `α`, and
  `cohomologyPullbackWithCoefficients_projection_inverseImageConstantIso`.
- `constantToContinuousH_frobenius`: for `A`, `ε` as above, `j > 0` and `y` in
  `Hᵠ(X̄, pr^* G)`, the additive map `y ↦ constantToContinuousH (Hᵠ(β) y)`
  sends the Frobenius operator to the `j`-th iterate of weil-conjectures'
  pullback `continuousSheafHPullback γ A q` on `Hᵠ(X̄_proét, C(-, A))`. Proof:
  the previous item turns the Frobenius operator into the cohomology pullback
  along `γʲ`, which is the `j`-th iterate of the one along `γ`
  (`cohomologyPullbackWithCoefficients_inverseImageConstantIso_pow`);
  `extToContinuousH_cohomologyPullbackWithCoefficients_inverseImageConstantIso`
  for `γ` intertwines that with `continuousSheafHPullback γ A q`, hence also
  the iterates.

When `G ≅ M_{X₀}` and `X̄` is quasi-compact and quasi-separated, `Hᵠ(β)` is an
isomorphism and the map of the last item is injective by
`injective_constantToContinuousH`.
