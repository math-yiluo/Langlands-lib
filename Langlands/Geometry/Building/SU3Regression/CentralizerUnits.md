# The centralizer of the split torus of the quasi-split `SU_3` and its zero subgroup

Module `Langlands.Geometry.Building.SU3Regression.CentralizerUnits`, namespaces
`Langlands.GroupScheme.HermitianRoot.SchemeModel` and `Langlands.Geometry.Building`.

## Content

Let `L/k` be a separable quadratic extension with conjugation `σ` and
`G = HermitianRoot.SchemeModel.groupScheme k L H w hw` the weighted Hermitian `SU_3`. Let
`i : S ⟶ G` be a torus with a `CentralizerDatum` `Z` (a representative `Z.j : Z.Z ⟶ G` of the
centralizer of `S`). Let `g ∈ G(k)` and `e : S ≅ G_m` satisfy `i ≫ inn(g) = e ≫ cocharacter`,
i.e. `g` conjugates `S` onto the split diagonal torus `t ↦ diag(t, 1, t⁻¹)`.

**`Z(k) ≅ Lˣ`.** The module `Langlands.Geometry.Building.SU3Regression.CentralizerNormValues`
defines the character `conjCharacter Z g e he` of `Z_L`. Its value at `z_L` is the last
diagonal entry of the diagonal matrix `g j(z) g⁻¹`, and every `y ∈ Lˣ` is such a value
(`exists_conjCharacter_eval_eq`). This module shows that `z ↦ conjCharacter(z_L)` is an
isomorphism `conjCharacterEquiv Z g e he : Z(k) ≃* Lˣ`. Injectivity holds because a diagonal
isometry `diag(d₁, d₂, d₃)` of determinant `1` with `d₃ = 1` is the identity:
`σ(d₁) d₃ = 1` gives `d₁ = 1`, and then `d₁ d₂ d₃ = 1` gives `d₂ = 1`.

**`Z(F)^0` as norm units.** Over a nonarchimedean local field `F` with a separable quadratic
extension `E`, take a valuation building datum `B` of `G = groupScheme F E H w hw` and a
zero datum `E₀ : ZeroSubgroupDatum B.i B.centralizer.j` (KP Definition 2.6.23). The main theorem
`exists_centralizerZero_eq_comap_normIntegerUnits` gives an isomorphism
`φ : Z(F) ≃* Eˣ` with

```text
Z(F)^0 = φ⁻¹(normIntegerUnits F E) = { z | N_{E/F}(φ z) ∈ 𝒪[F]ˣ }.
```

### Mathematical origin

KP (Kaletha–Prasad, *Bruhat–Tits theory: a new approach*) Lemma 2.6.27: for simply connected
`G`, `Z(F)^0` is `Z(F)^1`, the common kernel of the valuations `v_F ∘ χ` of the rational
characters `χ` of `Z`. In the Library this is the first half of
`ZeroSubgroupDatum.minimalLeviZeroComparison`, applied with
`HermitianRoot.SchemeModel.isSimplyConnected`. For `SU_3`, `Z = Z_G(S) ≅ R_{E/F} 𝔾_m`, and
`Z(F)^1` is the group of `y ∈ Eˣ` with `v_F(N_{E/F}(y)) = 0`. The Lean proof gets this from the
valuation of the centralizer, as follows.
- The restriction of `conjCharacter` to `S` is the character `conjRoot e`.
- The character lattice of `S ≅ 𝔾_m` is `ℤ · conjRoot e`.
- `v_F(N(conjCharacter(z_E))) = 2 ⟨conjRoot e, ν(z)⟩`, where `ν` is the integer centralizer
  valuation (`IntegerValuation.order_norm_rationalCharacterEval`). The right side vanishes
  exactly when `ν(z)` pairs to zero with every character of `S`, that is, when `z ∈ Z(F)^1`.

## Declarations

In namespace `Langlands.GroupScheme.HermitianRoot.SchemeModel`, for `Z`, `g`, `e`, `he` as above:

- `conjCharacterHom Z g e he : rationalPoints Z.Z →* Lˣ`: `rationalCharacterEval
  (conjCharacter Z g e he)` composed with `GaloisPointComparison.rationalExtend k L Z.Z`.
  `conjCharacterHom_apply` unfolds it.
- `conjCharacterHom_surjective`, `conjCharacterHom_injective`.
- `conjCharacterEquiv Z g e he : rationalPoints Z.Z ≃* Lˣ`, `MulEquiv.ofBijective` of
  `conjCharacterHom`; `conjCharacterEquiv_apply` unfolds it.

In namespace `Langlands.Geometry.Building`, for a nonarchimedean local field `F`:

- `fieldOrderUnits_toAdd_eq_normalizedUnitOrder`: `(Plancherel.fieldOrderUnits F a).toAdd =
  normalizedUnitOrder F (.ofMul a)` for `a : Fˣ`.
- `order_normalized_eq_normalizedUnitOrder`:
  `IntegerValuation.order (FML.normalizedMultiplicativeValuation F) a =
  (normalizedUnitOrder F (.ofMul a) : ℝ)`.
- `exists_centralizerZero_eq_comap_normIntegerUnits` (with `E/F` separable quadratic): for
  `B : ValuationBuildingData (HermitianRoot.SchemeModel.groupScheme F E H w hw)` and
  `E₀ : ZeroSubgroupDatum B.i B.centralizer.j`, there is
  `φ : rationalPoints B.centralizer.Z ≃* Eˣ` with
  `E₀.centralizerZero = (normIntegerUnits F E).comap φ`.

## Proofs

- `conjCharacterHom_surjective` is `exists_conjCharacter_eval_eq`.
- `conjCharacterHom_injective`. Let `P = g j(z) g⁻¹`; its matrix is diagonal
  (`rationalMatrix_map_eq_diagonal`, for the representative `isRepresentedBy_conj`). Its last
  entry is the value of `conjCharacter` (`rationalMatrix_map_last`), so it is `1`. The diagonal
  matrix preserves the form, so `diagonal_preservesForm_relations` gives `σ(d₁) d₃ = 1`, hence
  `d₁ = 1` (`conjugation_involutive`). The determinant of `P` is `1`
  (`rationalMatrixEquiv`), and `Matrix.det_diagonal` with `Fintype.prod_sum_type` gives
  `d₂ = 1`. So the matrix of `P` is `1`, and `P = 1` because `rationalMatrixEquiv` is injective.
  Finally `Z.j ≫ inn(g)` is a monomorphism, so `z = 1`.
- `fieldOrderUnits_toAdd_eq_normalizedUnitOrder` is `Plancherel.fieldOrderUnits_toAdd` and
  unfolding; `order_normalized_eq_normalizedUnitOrder` adds `IntegerValuation.order_normalized`.
- `exists_centralizerZero_eq_comap_normIntegerUnits`.
  1. `maximalSplitTorusConjugacy` gives `g`, `e` with `B.i ≫ inn(g) = e ≫ cocharacter`
     (`isMaximalSplitTorus_cocharacter`). Take `φ = conjCharacterEquiv B.centralizer g e he`.
  2. Rank one: `characterLattice.congr` along `e` and `eq_gmEndEquiv_zsmul` show that every
     character of `S` is `m • conjRoot e` for some `m : ℤ`.
  3. `E₀.minimalLeviZeroComparison` (first component, with `isSimplyConnected`) and
     `IntegerValuation.characterValuationKernel_normalized` turn `Z(F)^0` into
     `characterValuationKernel (FML.normalizedMultiplicativeValuation F) Z`.
  4. For `z ∈ Z(F)`, `IntegerValuation.order_norm_rationalCharacterEval` with
     `characterRestrict_conjCharacter` gives
     `v_F(N(φ z)) = 2 · eval (conjRoot e) (ν z)`, with `ν = centralizerValuation`.
     - If `z` is in the kernel, then `ν z = 1` (`centralizerValuation_ker`), so `v_F(N(φ z)) = 0`
       and `φ z ∈ normIntegerUnits F E` (`mem_normIntegerUnits_iff`).
     - Conversely, if `v_F(N(φ z)) = 0`, then `eval (conjRoot e) (ν z) = 0`. For every rational
       character `χ` of `Z`, `centralizerValuation_spec` and step 2 give
       `order (χ z) = m · eval (conjRoot e) (ν z) = 0`, so `z` is in the kernel
       (`mem_characterValuationKernel`, `orderUnits_eq_one_iff`).
