# The Weil sheaf of a lisse reduction system: the intermediate statements

The module `Langlands.Geometry.LambdaAdicWeilSheafInputs` splits the existence statement
`LambdaAdicWeilSheafStatement` of `Langlands.Geometry.LambdaAdicWeilSheaf` into five Prop-valued
statements, one for each step of its proof in the note
[The λ-adic comparison and the Weil sheaves of weil-conjectures](../../notes/geometry/lambda-adic-weil-sheaf-bridge.md)
(Joints 1, 3, 4 and 5). It proves one of them, `ClosedPointStalkFrobeniusStatement`
(`closedPointStalkFrobenius`), proves that the other four imply the target
(`lambdaAdicWeilSheafReduction`), and proves the lift lemma `fibreFrobeniusLift_left_eq`. It states
the other four statements and does not prove them.

## Setting

As in `Langlands.Geometry.LambdaAdicWeilSheaf`: `k` is a finite field with `q` elements,
`k̄ = AlgebraicClosure k`, `X₀` a separated scheme of finite type over `k` with structure
morphism `f` and `q`-power Frobenius `Φ₀` (`Scheme.Hom.modelFrobenius`), `X̄` the package's
geometric fibre with projection `p : X̄ → X₀` (`geometricFibre k X₀` is `X̄` as an object over
`k̄`), `Fr` its geometric Galois Frobenius, `ℓ ≠ char k` a prime, `P : CoefficientPresentation ℓ 𝒪 K`, and `L` a lisse reduction
system on `X₀`, with `S = L ⋙ p^*` its pullback to `X̄` (`fibreSystem`).

## Definitions and lemmas

- `adicDerivedCarrier k X₀ F₀ hc` is an `ℓ`-adic sheaf `F₀` on `X̄` (an `AdicSheaf`), carried by
  the package's equivalence `ProEtale.adicSheafEquivCondensedMod` to a module over `ℚ̲̄_ℓ` and
  placed in degree zero, as an object of the bounded constructible category `Realized ℓ X̄` when
  that module is constructible (`hc`).
- `derivedCarrier_eq_adicDerivedCarrier`: for a Weil sheaf `F`, `derivedCarrier F hF` is
  `adicDerivedCarrier k X₀ F.obj.carrier hF` (by definition).
- `fibreFrobeniusLift_left_eq` (the note, Joint 1): a morphism `Fj : X̄ ⟶ X̄` over `k̄` with
  `Fj ≫ p = p ≫ Φ₀ʲ` satisfies `Fj = F ≫ Frʲ`, where `F` is the absolute `qʲ`-power Frobenius
  of `X̄` (`fibreAbsoluteFrobenius`) and `Fr = 𝟙 × σ` the geometric Galois Frobenius
  (`fibreGaloisFrobenius`). This is the hypothesis `hFr` of the field
  `WeilSheafData.frobenius`, so a lift of the `j`-th Frobenius power always satisfies it.

  *Proof.* The package factors `F = Φʲ ≫ Fr⁻ʲ`, with `Φ = Φ₀ × 𝟙` the scheme Frobenius of `X̄`
  (`Scheme.Hom.iterateFrobenius_geometricFiber_mul_eq`), so `F ≫ Frʲ = Φʲ`. Two morphisms to
  the pullback `X̄ = X₀ ×_k k̄` agree when their composites with both projections agree
  (`Scheme.Hom.geometricFiber_hom_ext`). With the projection `p`: `Fj ≫ p = p ≫ Φ₀ʲ` by
  hypothesis and `Φʲ ≫ p = p ≫ Φ₀ʲ` by iterating `Φ ≫ p = p ≫ Φ₀`
  (`End.asHom_pow_comp_eq_comp_asHom_pow`). With the projection to `Spec k̄`: `Fj` is a morphism
  over `k̄`, and iterating `Φ ≫ a = a` gives `Φʲ ≫ a = a`.

## The statements

Each statement quantifies over all `k`, `X₀`, `ℓ`, `𝒪`, `K`, `P`, data and `L` as the target
does.

- `FibreLatticeStatement` (the lattice step; Bhatt–Scholze, Lemma 6.8.2 and
  Proposition 6.8.4(1); the note, Joint 3). Let `𝒪` be a complete discrete valuation ring of
  characteristic zero with finite residue field of characteristic `ℓ`, and `K` its fraction
  field. For realization data `D : RealizationData P` over `k̄`, the realization
  `(D.realize X̄).obj S` (the derived extension of scalars to `ℚ̲̄_ℓ` of the integral limit
  `lim_n S_n`) is isomorphic to `adicDerivedCarrier k X₀ F₀ hc` for a lisse `ℓ`-adic sheaf `F₀`
  on `X̄` (`IsAdicLisseSheaf F₀`) whose module over `ℚ̲̄_ℓ` is constructible. Only the
  realization enters here, so the statement uses `RealizationData`, and the hypotheses on `𝒪`
  appear only in this statement.
- `WeilSheafDataOfLatticeStatement` (Weil II, 1.1.14; the note, Joint 3). For comparison data
  `D : ComparisonData P` over `k̄`: if the realization of `S` is isomorphic to
  `adicDerivedCarrier k X₀ F₀ hc` for a lisse `ℓ`-adic sheaf `F₀` with constructible module,
  then `WeilSheafData X₀ D L` is nonempty. By Weil II, 1.1.14, a Weil sheaf on `X₀` is a sheaf
  on `X̄` with an isomorphism from its pullback along the Frobenius correspondence; here the
  Weil structure is the realized Frobenius correspondence of `S` for `j = 1`, carried to
  `Fr^* F₀ ≅ F₀` by `Φ^* ≅ Fr^*`, and the field `frobenius` for `j > 1` is the compatibility of
  this construction with composition of Frobenius powers.
- `StalkFrobeniusStatement` (the note, Joint 4): every `W : WeilSheafData X₀ D L` satisfies
  `W.StalkFrobenius` (S′), the stalk compatibility at geometric points fixed by a lift of a
  Frobenius power.
- `ClosedPointStalkFrobeniusStatement` (the note, Joint 4): every `W : WeilSheafData X₀ D L`
  satisfying (S′) satisfies `W.ClosedPointStalkFrobenius` (S), the compatibility with the
  `(j / d)`-th power of the Frobenius of the package's stalk at the closed point of degree `d`
  under the fixed point. The module proves it (below).
- `CohomologyFrobeniusStatement` (the note, Joint 5): when `X̄` is proper over `k̄`, every
  `W : WeilSheafData X₀ D L` satisfies `W.CohomologyFrobenius` (C), in every degree.

The last three statements are about arbitrary Weil sheaf data, because (S′), (S) and (C) involve
the data only through `W.iso`, `W.weilSheaf` and the field `W.frobenius`.

## Proof of (S) from (S′)

Fix `j > 0`, a lift `Fj : X̄ ⟶ X̄` over `k̄` with `Fj ≫ p = p ≫ Φ₀ʲ`, a geometric point `y` with
`y ≫ a = 𝟙` and `y = y ≫ Fj` (`fixedPoints a 𝟙 𝟙 Fj`, `a : X̄ → Spec k̄` the structure
morphism), and the closed point `x` of `X₀` under `y`, of degree `d = f.degreeOver x`. Write `σ`
for the geometric Frobenius of `Spec k̄`.

- `fixedPoint_comp_toAlgebraicClosure`: `y ≫ a = 𝟙`.
- `specGeometricFrobenius_pow_comp_fixedPoint_comp_proj`: `σ⁻ʲ ≫ y ≫ p = y ≫ p`. Indeed
  `y ≫ p = y ≫ Fj ≫ p = (y ≫ p) ≫ Φ₀ʲ`, and since `Φ₀` is the `q`-power Frobenius
  (`Scheme.Hom.isFrobenius_modelFrobenius`), `(y ≫ p) ≫ Φ₀ʲ = Spec (z ↦ z^{qʲ}) ≫ y ≫ p`
  (`Scheme.Hom.IsFrobenius.comp_pow_eq_specMap_frobeniusAlgHom_pow`), where
  `Spec (z ↦ z^{qʲ}) = σ⁻ʲ` (`Scheme.Hom.specGeometricFrobenius_pow_inv`).
- `fixedPoint_comp_geometricGaloisFrobenius_pow`: `y ≫ Frʲ = σʲ ≫ y`, the hypothesis of (S′) at
  `y`. The two sides agree after `p` (`Frʲ ≫ p = p` and the previous lemma) and after `a`
  (`Frʲ ≫ a = a ≫ σʲ` and `y ≫ a = 𝟙`), so they are equal by the universal property of the
  pullback `X̄` (`Scheme.Hom.geometricFiber_hom_ext`).
- `fixedPoint_mem_finitePoints_and_degreeOver_dvd`: the point `x` has finite residue field and
  `d ∣ j`. The `k̄`-point `y ≫ p` lies over `k` (`y ≫ a = 𝟙` and the pullback square) and is
  fixed by `Spec (z ↦ z^{qʲ})`, so it belongs to `f.fixedFieldPoints`, and the package's
  `Scheme.Hom.mem_finitePoints_of_mem_fixedFieldPoints` gives both claims.
- `comp_trans_eq_frobeniusEnd_comp`: if `e ∘ T = Frob_M ∘ e` and `φ : M ≃ N` is an isomorphism of
  Frobenius modules, then `(φ ∘ e) ∘ T = Frob_N ∘ (φ ∘ e)`.

`closedPointStalkFrobenius`: by the third lemma, (S′) at `y` gives a linear isomorphism `e′` from
the derived stalk at `y` to the stalk `F.stalkAt y j` of `F = W.weilSheaf`, conjugating the stalk
operator into its Frobenius. By the fourth lemma write `j = c · d`. Let `s_x` be the package's
geometric point over `x` (`Scheme.Hom.geometricFiberPointOfFinitePoint`), with
`s_x ≫ Frᵈ = σᵈ ≫ s_x`, so that `F.stalk x = F.stalkAt s_x d`; then
`s_x ≫ Fr^{c·d} = σ^{c·d} ≫ s_x` (`WeilSheaf.comp_geometricGaloisFrobenius_pow_mul`). The points
`y` and `s_x` lie over the same point `x` with finite residue field
(`Scheme.Hom.geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base`), so
`WeilSheaf.nonempty_equiv_stalkAt` gives an isomorphism of Frobenius modules
`φ : F.stalkAt y (c·d) ≃ F.stalkAt s_x (c·d)`. The Frobenius of `F.stalkAt s_x (c·d)` is the
`c`-th power of that of `F.stalk x` (`WeilSheaf.frobeniusEnd_stalkAt_mul`), and
`(c · d) / d = c`. The last lemma applied to `e′` and `φ` gives (S) with `e = φ ∘ e′`. This is
the route of steps 1–5 of Joint 4 of the note, with step 1 done through the package's fixed field
points.

## The reduction

`LambdaAdicWeilSheafReduction` states that `FibreLatticeStatement`,
`WeilSheafDataOfLatticeStatement`, `StalkFrobeniusStatement` and `CohomologyFrobeniusStatement`
imply `LambdaAdicWeilSheafStatement`; `lambdaAdicWeilSheafReduction` proves it. The lattice step,
applied to `D.realization`, gives `F₀`, its lisseness, the constructibility `hc` and an
isomorphism of the realization with `adicDerivedCarrier k X₀ F₀ hc`. The second statement turns
them into Weil sheaf data `W`; the third gives (S′) and the fourth (C) for `W`, and
`closedPointStalkFrobenius` gives (S) from (S′).

## Implementation notes

The module uses the settings of `Langlands.Geometry.LambdaAdicWeilSheaf`: the two global instances
`ModuleObjectRingedComparison.coefficientMonoid` and
`WeilConjectures.SixFunctors.integralModel_coefficientMonObj` are erased, and a local instance
`adicDerivedInputs` gives the derived categories of module sheaves the same small-hom
localization as the package's bounded constructible category (the same definition as the local
instance `adicDerived` of `Langlands.Geometry.LambdaAdicWeilSheaf`).

## Sources

- P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), 137–252: §§1.1.7–1.1.8,
  printed pp. 150–151 (Frobenius at points over finite fields); §1.1.14, printed
  p. 153 (a Weil sheaf on `X₀` as a sheaf on `X̄` with an isomorphism from its pullback along
  the Frobenius correspondence). Source ID `deligne-1980-weil-ii`.
- B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, Astérisque 369 (2015),
  arXiv:1309.1198v2: Lemma 6.8.2 and Proposition 6.8.4(1), printed pp. 58–59 (lisse
  `ℚ̄_ℓ`-sheaves and their lattices). Source ID `bhatt-scholze-2015-proetale-topology`.
- The package weil-conjectures, commit `a25955cde4f85f67bef3149a6efc3efe20c22132`, Apache License
  2.0. Source ID `formal-arithmetic-geometry-weil-conjectures-a25955c`.
