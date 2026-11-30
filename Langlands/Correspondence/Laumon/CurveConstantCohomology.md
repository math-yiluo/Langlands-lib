# Cohomology of a smooth proper curve with constant coefficients

Module `Langlands.Correspondence.Laumon.CurveConstantCohomology`, namespace
`Langlands.Henniart.Laumon`. It imports `Langlands.MathlibBase`, the statement module
[`Langlands.Correspondence.Laumon.EulerPoincare`](EulerPoincare.md) and modules of the
weil-conjectures package. It does not import `Mathlib` whole.

Throughout, `X` is a smooth proper geometrically connected curve of genus `g` over a field `k`.
The genus is `g = dim_k H⁰(X, Ω¹)` (`AlgebraicGeometry.Scheme.Hom.genus`), and `X_k̄` is the
geometric fibre over `k̄ = AlgebraicClosure k`. The module computes the cohomology of `X_k̄` with
constant coefficients in two settings: `ℓ`-adically for `k` finite, and with coefficients in a
finite field `Λ` of characteristic `ℓ ≠ char k`. In both, the dimensions are `1, 2g, 1` in
degrees `0, 1, 2` and `0` in all other degrees. Raynaud states this on p. 129 (`χ(C, ℤ/n) = 2 − 2g`)
and p. 136 (`H⁰ = H² = ℤ_ℓ`, `H¹ = T_ℓ J`). The general steps are stated in the generality in which
they hold.

## `ℓ`-adic coefficients (section `Adic`)

Here `k` is a finite field (`[Fintype k]`) and `ℓ` is a prime with `[Fact (ringChar k ≠ ℓ)]`.
For `X : Over (Spec (.of k))`, `compactCohomologyDimension k ℓ X 𝟙 n` is the dimension of
`H^n_c(X_k̄, -)` applied to the Weil realization of the monoidal unit
`𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)` (see
[`EulerPoincare`](EulerPoincare.md)).

- `compactCohomologyDimension_unit_of_isProper` (`[IsProper X.hom]`): the dimension equals
  `finrank (WeilSheaf.adicConstant k ℓ X.left).cohomology n`, the ordinary cohomology
  `H^n(X_k̄, ℚ̄_ℓ)` of the constant Weil sheaf. The Weil realization of the unit is the constant
  Weil complex (`WeilComplex.finiteBaseNativeDescentUnitIso`; the two monoidal units agree
  definitionally). Isomorphic Weil complexes have isomorphic compactly supported cohomology
  (`WeilComplex.compactlySupportedCohomologyEquivOfIso`). For `X` proper, compactly supported
  and ordinary cohomology agree (`WeilComplex.nonempty_equiv_compactlySupportedCohomology_cohomology`).

The other four results also assume `[SmoothOfRelativeDimension 1 X.hom]` and
`[GeometricallyConnected X.hom]`. Each starts with the comparison above.

- `compactCohomologyDimension_unit_zero`: the dimension in degree `0` is `1`, by
  `WeilSheaf.finrank_cohomology_zero_adicConstant` (geometric connectedness). Smoothness is not
  used.
- `compactCohomologyDimension_unit_two`: the dimension in degree `2` is `1`. The determinant
  factor `P_{2,ℓ}(T) = det(1 − T F | H²)` has degree `dim H²`
  (`Scheme.natDegree_frobeniusCharpolyRev`). By Poincaré duality it equals `1 − qT`
  (`Scheme.frobeniusCharpolyRev_two_mul` with `d = 1`), with `q = |k| ≠ 0` in `ℚ̄_ℓ`.
- `compactCohomologyDimension_unit_one`: the dimension in degree `1` is `2 * X.hom.genus`. By
  `Scheme.exists_isWeilFactorization_of_prime` with `d = 1`, the zeta function of `X` has a
  Weil factorization by integral polynomials `P_0, P_1, P_2` whose images in `ℚ̄_ℓ[T]` are
  the `P_{i,ℓ}`. The curve is geometrically integral
  (`GeometricallyIntegral.of_smooth_of_geometricallyConnected`), so
  `Scheme.Hom.natDegree_eq_two_mul_genus_of_isWeilFactorization` gives `deg P_1 = 2g`.
  Mapping `ℤ → ℚ̄_ℓ` is injective and preserves the degree, and `deg P_{1,ℓ} = dim H¹`.
- `compactCohomologyDimension_unit_eq_zero`: the dimension is `0` for `n ∉ {0, 1, 2}`, by
  `WeilSheaf.subsingleton_cohomology_adicConstant` with `d = 1` (vanishing outside `[0, 2d]`
  for smooth schemes). Geometric connectedness is not used.

Raynaud identifies `H¹(X_k̄, ℤ_ℓ)` with the Tate module `T_ℓ J` of the Jacobian (p. 136). The
Lean proof does not go through the Jacobian. It reads `dim H¹` off the degree of the
factor `P_1` of the zeta function, which weil-conjectures computes with Riemann–Roch.

## A numerical lemma (section `Numerical`)

`support_finite_and_alternatingSum_eq_two_sub_two_mul`: let `b : ℤ → ℕ` satisfy
`b 0 = 1`, `b 1 = 2 * g`, `b 2 = 1` and `b n = 0` otherwise. Then `Function.support b` is finite
and `∑ᶠ n, n.negOnePow * b n = 2 − 2 * g` in `ℤ`. The support lies in `{0, 1, 2}`, and the
finite sum is computed there (`finsum_eq_sum_of_support_subset`).

## Finite coefficients (sections `Torsion` and `TorsionCurve`)

Here `Λ : Type (u + 1)` is a field. The cohomology `torsionCompactCohomology Λ f G i` and
the constant sheaf `constantTorsionSheaf Λ Y` are those of [`EulerPoincare`](EulerPoincare.md).

- `natCard_sheafH_constantSheaf_of_nsmul_eq_zero`: let `p` be a prime and `M : Type (u + 1)` a
  finite abelian group with `p • x = 0` for all `x`. Then there is a `d` with `|M| = p^d` and,
  on every scheme `Y` and in every degree `q`,
  `|H^q(Y, M_Y)| = |H^q(Y, ℤ/p)|^d`. Here `H^q` is `Sheaf.H` of abelian étale sheaves,
  `M_Y` is the constant sheaf and `ℤ/p` is `Y.constantZMod p`. In the proof, `M` is a vector
  space over `𝔽_p` (as a module over `ULift (ZMod p)`) with a finite basis indexed by `B`, so
  `|M| = p^{|B|}`. The basis gives `M ≅ ∐_B 𝔽_p`. The constant-sheaf functor
  preserves this coproduct, which gives an isomorphism of sheaves
  `M_Y ≅ ⨁_B ℤ/p`. Sheaf cohomology is invariant under isomorphism
  (`Sheaf.H.map_bijective_of_iso`) and commutes with finite biproducts
  (`Abelian.Ext.addEquivBiproduct`). The construction is the one in the proof of
  weil-conjectures' `Scheme.constantSheaf_induction_of_finite`, keeping track of the number of
  summands.
- `finiteDimensional_and_finrank_eq_of_natCard_eq_pow`: a vector space `V` over a finite field
  `Λ` with `|V| = |Λ|^b` is finite-dimensional of dimension `b`
  (`Module.natCard_eq_pow_finrank` and injectivity of `n ↦ |Λ|^n`).
- `finrank_cohomology_constantTorsionSheaf` (`[Finite Λ]`, `Y` quasi-compact and
  quasi-separated): if `|H^q(Y, ℤ/ℓ)| = ℓ^b` for `ℓ = ringChar Λ`, then
  `Etale.cohomology (ModuleCat Λ) Y q` of the constant sheaf `Λ` in degree `0` is
  finite-dimensional of dimension `b`. As an abelian group it is `H^q` of the underlying abelian
  sheaf (`Etale.nonempty_cohomology_singleFunctor_iso_sheafH`). That sheaf is the constant
  sheaf on the additive group of `Λ` (`Etale.forget₂SheafConstantSheafIso`). Since
  `|Λ| = ℓ^d`, the first item gives cardinality `(ℓ^b)^d = |Λ|^b`.
- `torsionCompactCohomologyConstantIso`: for `f : Y ⟶ Spec k` with
  `[IsProper f.geometricFiberToAlgebraicClosure]`, an isomorphism
  `H^i_c(Y_k̄, Λ) ≅ H^i(Y_k̄, Λ)` of `Λ`-modules. The pullback of the constant sheaf to `Y_k̄` is
  constant (`Scheme.upperStarConstantSheafIso`). For the proper morphism `Y_k̄ ⟶ Spec k̄`,
  compactly supported and ordinary derived global sections agree
  (`Etale.compactlySupportedGlobalSectionsIsoOfIsProper`).
- `natCast_ne_zero_algebraicClosure`: a prime `ℓ ≠ ringChar k` is nonzero in `k̄`.

The remaining results assume `f : Y ⟶ Spec (.of k)` with `[SmoothOfRelativeDimension 1 f]`,
`[IsProper f]` and `[GeometricallyConnected f]`, for an arbitrary field `k`.

- `geometricFiber_smooth_proper_connected_genus`: `f.geometricFiberToAlgebraicClosure` is smooth of relative
  dimension one and proper, `Y_k̄` is connected, and its genus is `f.genus`. The geometric fibre
  is the base change `f.baseChangeField (AlgebraicClosure k)` by definition, so
  `Scheme.Hom.baseChangeField_isCurve` and `Scheme.Hom.genus_baseChangeField` apply.
  Connectedness is `connectedSpace_geometricFiber`.
- `natCard_sheafH_constantZMod_geometricFiber`: for `ℓ` nonzero in `k̄`,
  `|H⁰(Y_k̄, ℤ/ℓ)| = ℓ^1`, `|H¹(Y_k̄, ℤ/ℓ)| = ℓ^{2g}`, `|H²(Y_k̄, ℤ/ℓ)| = ℓ^1` and
  `|H^q(Y_k̄, ℤ/ℓ)| = ℓ^0` for `q > 2`. The geometric fibre is a smooth proper connected curve
  (`Scheme.isConnectedCurve_of_smoothOfRelativeDimension_one`). weil-conjectures'
  `IsConnectedCurve.sheafH_constantZMod_of_isProper` gives `H⁰ ≅ ℤ/ℓ`,
  `H¹ ≅ (ℤ/ℓ)^{2g}`, `H² ≅ ℤ/ℓ` and the vanishing above degree two. Its proof uses the Kummer
  sequence, which identifies `H¹` with the `ℓ`-torsion `Pic[ℓ]` and `H²` with `Pic/ℓ`.

Section `Dimension` adds `[Finite Λ]` and `hΛ : ringChar Λ ≠ ringChar k`.

- `finiteDimensional_finrank_torsionCompactCohomology_constant_of_natCard`: if
  `|H^q(Y_k̄, ℤ/ℓ)| = ℓ^b` for `ℓ = ringChar Λ`, then `H^q_c(Y_k̄, Λ)` is finite-dimensional of
  dimension `b`. This combines `torsionCompactCohomologyConstantIso` with
  `finrank_cohomology_constantTorsionSheaf`. `Y_k̄` is Noetherian (`Scheme.isNoetherian_of_isProper`),
  hence quasi-compact and quasi-separated. This lemma does not use `hΛ`.
- `subsingleton_torsionCompactCohomology_constant_of_neg`: `H^i_c(Y_k̄, Λ) = 0` for `i < 0`,
  by `Etale.isZero_cohomology_singleFunctor_of_neg`. This lemma uses neither `[Finite Λ]` nor `hΛ`.
- `finiteDimensional_torsionCompactCohomology_constant`: every `H^i_c(Y_k̄, Λ)` is
  finite-dimensional.
- `finrank_torsionCompactCohomology_constant_zero`, `_one`, `_two`, `_eq_zero`: the dimensions
  are `1`, `2 * f.genus`, `1` and `0` for `i ∉ {0, 1, 2}`.

The last four take `ℓ = ringChar Λ`. It is prime because `Λ` is a finite field, and nonzero in
`k̄` by `hΛ`. They combine the two previous bullets with
`natCard_sheafH_constantZMod_geometricFiber`.

## Sources

- Raynaud, *Caractéristique d'Euler–Poincaré d'un faisceau et cohomologie des variétés
  abéliennes*, Séminaire Bourbaki 286 (1965): p. 129 (`χ(C, ℤ/nℤ) = 2 − 2g` for `n` prime to
  the characteristic), the proof of Lemme 1 on pp. 133–134, and p. 136 (`H⁰ = H² = ℤ_ℓ`,
  `H¹ = T_ℓ J`) (`raynaud-1965-bourbaki-286-euler-poincare`, SHA-256
  `fd0cf10b653f40e43f2ef7211fed427b7c5c80022c42bedecbf1544b050baa40`).
- weil-conjectures, commit `a25955cde4f85f67bef3149a6efc3efe20c22132`, for every
  `AlgebraicGeometry.*` result cited above.

## Axioms

The final theorem `Langlands.Henniart.Laumon.curveConstantEulerCharacteristic`
([proof module](CurveConstantEulerCharacteristicProof.md)) uses every result of this module, directly or
through another one. `#print axioms` of that theorem reports `propext`, `Classical.choice` and
`Quot.sound`, so these are the only axioms the results of this module depend on.
