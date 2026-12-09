# The Weil sheaf of a lisse reduction system

This module joins the comparison of the Library's λ-adic cohomology with the pro-étale
realization (`Langlands.Geometry.LambdaAdicRealization`, `Langlands.Geometry.LambdaAdicComparison`)
to the Weil sheaves of the pinned package weil-conjectures (commit `a25955cd`). It contains
definitions and Prop-valued statements; it proves none of the statements. The design, the
conventions and the routes of the proofs are in the note
[The λ-adic comparison and the Weil sheaves of weil-conjectures](../../notes/geometry/lambda-adic-weil-sheaf-bridge.md).

## Setting

`k` is a finite field with `q` elements, `k̄ = AlgebraicClosure k`, and `X₀` a scheme with
`[X₀.Over (Spec k)]`, separated and of finite type. The package's geometric fibre
`X̄ = (X₀ ↘ Spec k).geometricFiber` comes with the projection `p` to `X₀`, the structure
morphism `a` to `Spec k̄`, the geometric Galois Frobenius `Fr = 𝟙 × σ` (`σ = Spec γ`, `γ` the
inverse of `z ↦ z^q`), with `Fr ≫ p = p`, and the scheme Frobenius `Φ = Φ₀ × 𝟙`, `Φ₀` the
`q`-power Frobenius of `X₀`. `geometricFibre k X₀` is `X̄` as an object of
`SeparatedFiniteType k̄` (base `a`), so that comparison data `D : ComparisonData P` over
`Ω = k̄` apply to it. `ℓ ≠ char k` is a prime and `P : CoefficientPresentation ℓ 𝒪 K`.

## Definitions

- `fibreSystem X₀ D L` is the pullback `S = L ⋙ p^*` of a lisse system on `X₀`.
- `fibreFrobeniusCoefficient X₀ D L j Fj hFj` is the Library's Frobenius structure
  `Fj^* S ⟶ S`, the whiskering of `frobeniusCoefficient (X₀ ↘ Spec k) p Fj j hFj`, for a lift
  `Fj : X̄ ⟶ X̄` over `k̄` with `Fj ≫ p = p ≫ Φ₀ʲ`.
- `condensedCarrier F` is the underlying sheaf of a Weil sheaf `F` carried by the package's
  equivalence `ProEtale.adicSheafEquivCondensedMod` to a module over the condensed coefficients
  `ℚ̲̄_ℓ` (`rationalRing ℓ X̄`), the category of the Library's realization.
- `fibreGaloisFrobenius k X₀ j` is `Frʲ` and `fibreAbsoluteFrobenius k X₀ j` the absolute
  `qʲ`-power Frobenius `F` of `X̄`.
- `fibreFrobeniusPullbackIso j Fj hFr : Fj^* ≅ (Frʲ)^*` on `ℚ̲̄_ℓ`-modules, for
  `Fj = F ≫ Frʲ`: the composition of pullbacks and the package's trivialization
  `ProEtale.CondensedRing.upperStarIterateFrobeniusIso` of `F^*`. The package factors
  `F = Φʲ ≫ (Frʲ)⁻¹` (`Scheme.Hom.iterateFrobenius_geometricFiber_mul_eq`); the lift of the
  `j`-th Frobenius power on `X̄` is `Φʲ`, so it satisfies `hFr`.
- `condensedFrobeniusPowIso F j : (Frʲ)^* E(F) ≅ E(F)` is the iterated Weil structure
  `WeilSheaf.frobeniusPowIso F j` carried to the condensed carrier through
  `(Frʲ)^* ≅ (Fr⁻ʲ)_*` (`ProEtale.CondensedRing.upperStarIsoLowerStarInv`) and the pushforward
  compatibility of the two models (`ProEtale.adicLowerStarCompCondensedModIso`).
- `derivedCarrier F hF` is the condensed carrier in degree zero, an object of the bounded
  constructible category `Realized ℓ X̄` when the carrier is constructible (`hF`).
- `singlePullbackIso` is the package's `boundedConstructibleUpperStarSingleFunctorIso`
  (derived pullback of a module in degree zero), and `singleIso` places an isomorphism of
  modules in degree zero.
- `derivedFrobeniusIso F hF j Fj hFr : L Fj^*(derivedCarrier F hF) ≅ derivedCarrier F hF` is
  `singlePullbackIso` followed by `fibreFrobeniusPullbackIso` and `condensedFrobeniusPowIso`.
- `stalkDiagramIso` identifies the stalk diagram `((S ⋙ 𝟙^*) ⋙ y^*) ⋙ Γ` of `localOperator`
  for the identity correspondence with the diagram `S ⋙ (y^* ⋙ Γ)` of `etaleStalk`, through
  `inverseImageId`.
- `WeilSheafData.stalkOperator W j Fj hFj y` is the endomorphism `T_y` of the derived stalk
  `(proEtaleStalk ℓ y 0).obj (derivedCarrier W.weilSheaf W.constructible)` at a geometric point
  `y : fixedPoints a (𝟙 X̄) (𝟙 X̄) Fj`: the Library's `localOperator` at `y` for the Frobenius
  structure `fibreFrobeniusCoefficient` and the identity correspondence, extended to `ℚ̄_ℓ`
  (`extendedLambdaModules P`) and carried by `stalkDiagramIso`, `D.stalkIso X̄ y` and the field
  `iso` of `W`.

## The Weil sheaf data (W)

`WeilSheafData X₀ D L` consists of

- `weilSheaf : WeilSheaf k ℓ X₀` with `isLisse : weilSheaf.IsLisse`;
- `constructible`: the condensed carrier of the Weil sheaf is a constructible module
  (`ProEtale.IsConstructibleModuleObject`), so that `derivedCarrier weilSheaf constructible` is
  an object of `Realized ℓ X̄`;
- `iso : (D.realization.realize X̄).obj S ≅ derivedCarrier weilSheaf constructible` in
  `Realized ℓ X̄`;
- `frobenius`: for every `j > 0` and every `Fj : X̄ ⟶ X̄` over `k̄` with `Fj ≫ p = p ≫ Φ₀ʲ` and
  `Fj = F ≫ Frʲ`, the map `D.realization.pullbackCoefficient Fj (fibreFrobeniusCoefficient …)`
  on realizations equals `(ordinaryPullback ℓ Fj).map iso.hom ≫ (derivedFrobeniusIso …).hom ≫
  iso.inv`. Exactly one `Fj` satisfies the two hypotheses (the lift `Φʲ`), so the field
  constrains that lift.

The Weil structure of `weilSheaf` is thus the realized Frobenius correspondence of `S` under `D`:
by Weil II, 1.1.14, a Weil sheaf on `X₀` is a sheaf on `X̄` with an isomorphism `Φ^* F ≅ F`, and
`frobenius` for `j = 1` says that this isomorphism is the image under `D` of the Library's
`frobeniusCoefficient`. The data do not ask that `weilSheaf` be the pullback
`WeilSheaf.geometricFiberPullback` of a lisse sheaf on `X₀`. By Weil II, 1.1.11 and 1.1.14, a
`ℚ̄_ℓ`-Weil sheaf need not come from `X₀`; and for the pullback `p^* H` of a model `H`, with its
canonical Weil structure, `frobenius` would compare the canonical structure with the
`pullbackIso` field of the arbitrary comparison data `D`, a comparison that no field of
`ComparisonData` states and that the note linked above (joint 3) does not derive from them. The purity
statements use `isLisse`, the stalks and the cohomology, not a model on `X₀`.

## The statements

- `WeilSheafData.CohomologyFrobenius` (C), for `X̄` proper over `k̄`: for every degree
  `i : ℕ`, every `j > 0` and every lift `Fj`, there is a `ℚ̄_ℓ`-linear isomorphism `e` from
  degree `i` of the compactly supported cohomology of the derived carrier to
  `(weilSheaf.cohomology (i : ℤ)).carrier` such that the operator `frobeniusOperator i φ` on
  `K ⊗ lim_n Hⁱ(X̄, S_n)`, extended to `ℚ̄_ℓ` (`extendedLambdaModules P`) and carried by
  `D.cohomologyIso X̄ i` and `iso`, becomes `(weilSheaf.cohomology (i : ℤ)).frobeniusEnd ^ j`
  under `e`. The degrees are natural numbers because `ComparisonData.cohomologyIso` and
  `frobeniusOperator` are indexed by `ℕ`, and the package's cohomology by `ℤ`. The note linked
  above describes a route to (C) through the comparison (C̃) of its joint 5, between the
  package's cohomology of a Weil sheaf on `X̄` and the compactly supported cohomology of its
  derived carrier.
- `WeilSheafData.StalkFrobenius` (S′), at a geometric point: for every `j > 0`, every lift
  `Fj` and every `y : fixedPoints a (𝟙 X̄) (𝟙 X̄) Fj` with `hy : y ≫ Frʲ = σʲ ≫ y`, there is a
  linear isomorphism `e` from the derived stalk at `y` of the derived carrier to the carrier of
  the package's stalk `weilSheaf.stalkAt y j hy` such that `e ∘ stalkOperator = Frob ∘ e`, where
  `Frob` is the Frobenius of `weilSheaf.stalkAt y j hy`. Every point fixed by the lift satisfies
  `y ≫ Frʲ = σʲ ≫ y`.
- `WeilSheafData.ClosedPointStalkFrobenius` (S), at a closed point: for every `j > 0`, every
  lift `Fj`, every `y` fixed by `Fj` and every `x : X₀.finitePoints` with
  `(y ≫ p)(closed point) = x`, of degree `d = (X₀ ↘ Spec k).degreeOver x`, there is a linear
  isomorphism `e` from the derived stalk at `y` to the carrier of the package's stalk
  `weilSheaf.stalk x` (taken at the package's chosen geometric point over `x`, with exponent
  `d`) such that `e ∘ stalkOperator = (weilSheaf.stalk x).frobeniusEnd ^ (j / d) ∘ e`. For such
  `y` and `x` the degree `d` divides `j`, since `y ≫ p` factors through the subfield of `k̄` of
  degree `j` over `k`.
- `LambdaAdicWeilSheafStatement`: for `k`, `X₀`, `𝒪` a complete discrete valuation ring of
  characteristic zero with finite residue field of characteristic `ℓ ≠ char k`, `K` its
  fraction field, `P`, `D` over `k̄`, and every lisse system `L` on `X₀`, there are data
  `W : WeilSheafData X₀ D L` satisfying (S′) and (S), and satisfying (C) whenever `X̄` is
  proper over `k̄`.
- `PointwisePurityTransportStatement`: if data `W` satisfy (S) and `L` is
  `IsPointwisePure (X₀ ↘ Spec k) p a L K w`, then `W.weilSheaf` is punctually `ι`-pure of weight
  `w` (`WeilSheaf.IsPunctuallyPureOfWeight`) for every `ι : ℚ̄_ℓ →+* ℂ`. At a closed point `x`
  of degree `d` one takes `j = d`, the lift `Φᵈ` and the package's point over `x`, which is fixed
  by `Φᵈ`; then (S) with `j / d = 1` makes `(weilSheaf.stalk x).frobeniusEnd` conjugate to the
  scalar extension of the local operator, whose eigenvalues are Weil numbers of weight `w` for
  `q^d = residueCard x`.
- `PureEigenvalueWeilNumberStatement`: for `q > 1`, `w ∈ ℤ` and `α ∈ ℚ̄_ℓ` with
  `‖ι α‖ = q^{w/2}` for every `ι : ℚ̄_ℓ →+* ℂ`, the element `α` is algebraic over `ℚ` and
  `IsWeilNumber (qʲ) w (ι (αʲ))` for every `j` and every `ι`.
- `GeometricFibreIndependenceStatement`: for two pullback squares `(Ω, pr, s)` and
  `(Ω', pr', s')` of `X₀` along algebraic closures of `k`, a system `L`, `j > 0` and the lifts
  `Fj`, `Fj'`: for every `i` the operators `frobeniusOperator i φ` and `frobeniusOperator i φ'`
  on `K ⊗ lim_n Hⁱ` are conjugate by a `K`-linear isomorphism. The local operators on
  `K ⊗ lim_n` of the stalks are conjugate at corresponding fixed points. For every
  isomorphism `e : Spec Ω' ≅ Spec Ω` over `Spec k` and every isomorphism `g : X' ≅ X` of the
  two squares (`g ≫ pr = pr'` and `g ≫ s = s' ≫ e`), they are conjugate at every pair of
  points `y'` fixed by `Fj'` and `y` fixed by `Fj` with `y' ≫ g = e ≫ y`. Such `e` come from the
  `k`-algebra isomorphisms `Ω ≃ Ω'`, and `g` is then the isomorphism of the two pullbacks that
  `e` induces. The point `y = e⁻¹ ≫ y' ≫ g` is the image of `y'` under the bijection of fixed
  points `EtaleFrobeniusCorrespondenceLefschetz.fixedPointsEquivOfIso` built from `g`, `g`
  and `e`. That bijection needs `Fj' ≫ g = g ≫ Fj`, which holds because both sides have the
  same composites with `pr` and with `s` and `X` is a pullback. The statement assumes no finiteness of the systems. Where the `K`-spaces are
  finite-dimensional, the conjugacies give the agreement of the characteristic polynomials.

## Hypotheses not in the purity statements

None of these statements assumes smoothness. The package theorem
`WeilSheaf.isPureOfWeightOver_cohomology_of_isLisse` needs `SmoothOfRelativeDimension d`, while
`SmoothProperLisseSystemPurityStatement` assumes `Smooth` only; a proof of the latter through
this module splits `X₀` into its open and closed parts of pure relative dimension. (C) asks for
the properness of `X̄`, which follows from that of `X₀` by base change; the comparison
`ComparisonData.cohomologyIso` it uses is stated for proper geometric schemes.

## Implementation notes

The ring structure of `condensedRingObj Λ X` in the bounded constructible categories is
`Functor.monObjObj`; the module erases the global instances
`ModuleObjectRingedComparison.coefficientMonoid` and
`WeilConjectures.SixFunctors.integralModel_coefficientMonObj` and opens `CategoryTheory.Obj` so
that its terms agree with those of the package. Morphisms of the geometric fibre are typed on the
object `(geometricFibre k X₀).base.left`. The derived categories of condensed modules use the
local instance of `LambdaAdicRealization`.

## Sources

- P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), 137–252: §1.1.1, printed
  pp. 146–147; §§1.1.7–1.1.8, pp. 150–151 (Frobenius at points over finite fields);
  Définition 1.1.10 and §1.1.11, pp. 151–152 (Weil sheaves; sheaves on `X₀` as the Weil sheaves
  whose action extends to the Galois group); §1.1.14, p. 153 (a Weil sheaf on `X₀` as a sheaf on
  `X̄` with an isomorphism from its pullback along the Frobenius correspondence);
  §§1.2.1–1.2.2, p. 153 (weights, pointwise purity); Corollaire 3.3.6, p. 206. Source ID
  `deligne-1980-weil-ii`.
- P. Deligne, *Rapport sur la formule des traces*, SGA 4½, Lecture Notes in Math. 569 (1977):
  §§1.1–1.2, printed pp. 77–78 (Frobenius morphism and correspondence); §1.5, p. 79 (change of
  finite field); §1.8, p. 80 (the Frobenius correspondence is the geometric Frobenius). Source ID
  `deligne-1977-sga4-half-cohomologie-etale`.
- B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, Astérisque 369 (2015),
  arXiv:1309.1198v2, §6.8. Source ID `bhatt-scholze-2015-proetale-topology`.
- The package weil-conjectures, commit `a25955cde4f85f67bef3149a6efc3efe20c22132`, Apache License
  2.0. Source ID `formal-arithmetic-geometry-weil-conjectures-a25955c`.
