# The compactly supported Euler characteristic of a curve and its constant field

Module `Langlands.Correspondence.Laumon.CompactEulerCharacteristicConstantField`, namespace
`Langlands.Henniart.Laumon`.

Let `k` be a finite field and `ℓ` a prime different from the characteristic of `k`
(hypotheses `[Fact ℓ.Prime]` and `[Fact (ringChar k ≠ ℓ)]`). Every cohomological result below
carries this hypothesis. In the tower formulas, `κ` is a finite extension of `k`; the lemmas
also assume `ringChar κ ≠ ℓ`, which holds because `κ` has the same characteristic as `k`
(`Algebra.ringChar_eq`), and this is how `compactEulerCharacteristic_unit_eq_two_mul_eulerChar`
supplies it.

The Library result `curveConstantEulerCharacteristic` computes
`χ_c(X_k̄, ℚ̄_ℓ) = 2 - 2g` for a proper smooth curve `X` that is geometrically connected over
the finite field `k`. This module removes the geometric connectedness. It proves
`χ_c(X_k̄, ℚ̄_ℓ) = 2 χ(X, 𝒪_X)` for every proper smooth integral curve over `k` and every prime
`ℓ ≠ char k`, where
`χ(X, 𝒪_X) = dim_k H⁰(X, 𝒪_X) - dim_k H¹(X, 𝒪_X)`. In the geometrically connected case this is
`2 - 2g`, since then `H⁰(X, 𝒪_X) = k` and `dim_k H¹(X, 𝒪_X) = g`.

Here `χ_c(X_k̄, ℚ̄_ℓ)` is `compactEulerCharacteristic k ℓ X 𝟙_`, the alternating sum of the
dimensions `compactCohomologyDimension` of the compactly supported cohomology of the monoidal
unit `𝟙_` of `Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧`.

## Main results

All cohomological results, that is every result except the algebraic lemma `coe_expand`, assume
that `ℓ` is a prime with `ℓ ≠ char k`.

* `frobeniusCharpolyRev_ne_zero`, `natDegree_prod_frobeniusCharpolyRev`,
  `prod_frobeniusCharpolyRev_ne_zero`, `sum_negOnePow_finrank_cohomology_adicConstant`: for `X`
  quasi-compact, quasi-separated and locally of finite type over the finite field `k`, the
  polynomials `P_i(T) = det(1 - T F | H^i(X_k̄, ℚ̄_ℓ))` (`Scheme.frobeniusCharpolyRev`) are
  nonzero of degree `dim H^i`, and
  `Σ_{i ≤ 2e} (-1)^i dim H^i(X_k̄, ℚ̄_ℓ) = deg ∏_{i even} P_i - deg ∏_{i odd} P_i`, the products
  over `i ≤ 2e` (`Scheme.evenFrobeniusProduct`, `Scheme.oddFrobeniusProduct`).
* `coe_expand`: for a commutative ring `R`, an integer `d > 0` and `p ∈ R[T]`, the power series
  of the polynomial `p(T^d)` is the expansion `T ↦ T^d` of the power series of `p`
  (`Polynomial.expand`, and `PowerSeries.expand`, which requires `d ≠ 0`).
* `sum_negOnePow_finrank_cohomology_adicConstant_comp_specMap`: let `κ/k` be a finite extension
  (with `ℓ ≠ char κ = char k`) and `X` proper and smooth of relative dimension `e` both over `k`
  and over `κ`, with
  `(X ↘ Spec κ) ≫ Spec.map (k → κ) = X ↘ Spec k`. Then
  `Σ_{i ≤ 2e} (-1)^i dim H^i(X_k̄, ℚ̄_ℓ) = [κ : k] · Σ_{i ≤ 2e} (-1)^i dim H^i(X_κ̄, ℚ̄_ℓ)`, the
  second cohomology computed for `X` as a `κ`-scheme.
* `compactEulerCharacteristic_unit_eq_sum`: for `X : Over (Spec k)` proper and smooth of relative
  dimension `e`, `χ_c(X_k̄, ℚ̄_ℓ) = Σ_{i ≤ 2e} (-1)^i dim H^i(X_k̄, ℚ̄_ℓ)`, the cohomology of the
  constant Weil sheaf (`WeilSheaf.adicConstant`).
* `compactEulerCharacteristic_unit_comp_specMap`: let `X : Over (Spec k)` be proper and smooth
  of relative dimension `e`, and `q : X.left ⟶ Spec κ` proper and smooth of relative dimension `e`
  with `q ≫ Spec.map (k → κ) = X.hom`, for a finite extension `κ/k` (with
  `ℓ ≠ char κ = char k`). Then
  `χ_c(X_k̄, ℚ̄_ℓ) = [κ : k] · χ_c(X_κ̄, ℚ̄_ℓ)`, the second for `Over.mk q`.
* `compactEulerCharacteristic_unit_eq_two_mul_eulerChar`: for `X : Over (Spec k)` with `X.left`
  integral and `X.hom` proper and smooth of relative dimension `1`,
  `χ_c(X_k̄, ℚ̄_ℓ) = 2 χ_k(X, 𝒪_X)` (`Scheme.Modules.eulerChar k` of the unit sheaf of modules).

## Proofs

*Degrees of the determinant factors.* The constant coefficient of `P_i` is `1`
(`Scheme.coeff_zero_frobeniusCharpolyRev`), so `P_i ≠ 0`, and
`Scheme.natDegree_frobeniusCharpolyRev` gives `deg P_i = dim H^i`. The degree of a product of
nonzero polynomials is the sum of the degrees. Splitting `Σ_{i ≤ 2e} (-1)^i dim H^i` into even and
odd `i` gives the degree difference.

*Tower.* Let `d = [κ : k]`. By `Langlands.AlgebraicGeometry.zetaSeries_comp_specMap`,
`Z(X/k, T) = Z(X/κ, T^d)`. The Grothendieck–Lefschetz trace formula in the form
`Scheme.map_zetaSeries_mul_evenFrobeniusProduct` gives `Z(X/k) · E_k = O_k` and
`Z(X/κ) · E_κ = O_κ` in `ℚ̄_ℓ⟦T⟧`, where `E` and `O` are the even and odd products over `k` and
over `κ`. Expanding the second identity by `T ↦ T^d` and substituting the first gives the
polynomial identity `O_k · E_κ(T^d) = E_k · O_κ(T^d)`. All four polynomials are nonzero, so
taking degrees with `Polynomial.natDegree_expand` gives
`deg O_k + d deg E_κ = deg E_k + d deg O_κ`. The previous paragraph turns this into the stated
identity.

*Euler characteristic as a finite sum.* `compactCohomologyDimension_unit_of_isProper` (module
`Langlands.Correspondence.Laumon.CurveConstantCohomology`) identifies `compactCohomologyDimension`
of the unit in degree `i` with `dim H^i(X_k̄, ℚ̄_ℓ)`. That dimension vanishes for `i < 0` and for
`i > 2e` (`WeilSheaf.subsingleton_cohomology_adicConstant`). So the `finsum` defining
`compactEulerCharacteristic` is the sum over `0 ≤ i ≤ 2e` (`finsum_eq_sum_of_support_subset`).
The tower formula for `compactEulerCharacteristic` follows by applying this over `k` and over
`κ` and using the tower identity. The local instances `isProper_overMk` and
`smoothOfRelativeDimension_overMk` transport properness and smoothness to `Over.mk q`.

*`χ_c = 2 χ(𝒪)`.* Let `κ = Γ(X, 𝒪_X)` with `q : X.left ⟶ Spec κ` from
`Langlands.AlgebraicGeometry.exists_constantField`. Over `κ` the curve is proper, smooth and
geometrically connected, and `κ → Γ(X, 𝒪_X)` is bijective (`Scheme.GlobalSectionsBijective`).
Then:

1. `χ_c(X_k̄, ℚ̄_ℓ) = [κ : k] · χ_c(X_κ̄, ℚ̄_ℓ)` by the tower formula;
2. `χ_c(X_κ̄, ℚ̄_ℓ) = 2 - 2g` with `g` the genus of `Over.mk q` (`curveConstantEulerCharacteristic`),
   and `g = p_a(X/κ)` (`Scheme.genus_eq_arithmeticGenus`);
3. `χ_κ(X, 𝒪_X) = 1 - p_a(X/κ)` (`Scheme.eulerChar_unit_eq`, using the bijectivity);
4. `χ_k(X, 𝒪_X) = [κ : k] · χ_κ(X, 𝒪_X)` (`Langlands.AlgebraicGeometry.eulerChar_eq_finrank_mul`).

Combining, `χ_c(X_k̄, ℚ̄_ℓ) = [κ : k](2 - 2 p_a) = 2 [κ : k] χ_κ(X, 𝒪_X) = 2 χ_k(X, 𝒪_X)`.

## Provenance

For a curve that is not geometrically connected, the identity `χ_c = 2 χ(𝒪)` is the form of
`χ(C) = 2 - 2g` (Raynaud, Séminaire Bourbaki 286, p. 129) that holds without geometric
connectedness. It is derived here from the geometrically connected case over the constant field.
The zeta-function argument for the tower formula is standard, and no source text is followed.

## Axioms

Every theorem of this module is used in the proof of
`Langlands.Henniart.Laumon.finitePushforwardRiemannHurwitz` (module
`Langlands.Correspondence.Laumon.FinitePushforwardRiemannHurwitzProof`), and `#print axioms` for
that theorem, checked in the pinned environment, lists only `propext`, `Classical.choice` and
`Quot.sound`.
