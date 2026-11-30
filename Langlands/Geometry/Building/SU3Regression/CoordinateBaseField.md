# The quasi-split `SU_3`: the base field of rank-one coordinates

The module `Langlands.Geometry.Building.SU3Regression.CoordinateBaseField` proves that the
base field of `SU_3` rank-one coordinates of the quasi-split `SU_3` is the ground field. For the
Library's model this makes precise the identification of KP §2.7 (printed pp. 108–110): the
root groups `U_{±a}` of the quasi-split `SU_3` of `L/k` are parametrized by KP's group
`U_{L/k}`, with base field `k`.

## Setting

`G = HermitianRoot.SchemeModel.groupScheme k L H w hw` is the special unitary group of the
weighted Hermitian form on `L³`, for a separable quadratic extension `L/k` with conjugation `σ`.
`i : S ⟶ G` is a split torus with centralizer datum `Z`. The centralizer `Z.Z` is a torus
(`hZ`). An element `g ∈ G(k)` and an isomorphism `e : S ≅ 𝔾_m` satisfy
`i ≫ inn(g) = e ≫ cocharacter`, where `cocharacter` is the diagonal cocharacter
`t ↦ diag(t, 1, t⁻¹)` (`he`). `conjCharacter Z g e he` is the character of `Z_L` given by the
last diagonal entry after conjugation by `g` (module
`Langlands.Geometry.Building.SU3Regression.CentralizerNormValues`). `C` is a system of algebraic
`SU_3` rank-one coordinates (`AlgebraicSU3RootCoordinates`) for the root `conjRoot e`, on a
quadratic tower `C.base ⊂ C.extension` of finite separable extensions of `k`.

## Declarations

In the namespace `Langlands.GroupScheme.HermitianRoot.SchemeModel`:

* `centralizer_map_injective`: `Z(k) → G(k)` is injective, since `Z.j` is a closed immersion.
* `eq_one_of_conjCharacter_eval_eq_one` and `conjCharacter_eval_injective`: `conjCharacter`
  is injective on `Z(k)`. After conjugation by `g`, a point of `Z(k)` is a diagonal matrix
  `diag(d₁, d₂, d₃)` (`rationalMatrix_map_eq_diagonal`, module
  `Langlands.GroupScheme.Examples.HermitianRootCentralizerCharacter`) preserving the Hermitian form, of
  determinant one. If `d₃ = 1`, the form relation `σ(d₁) d₃ = 1`
  (`diagonal_preservesForm_relations`) gives `d₁ = 1`, and the determinant gives `d₂ = 1`.
* `conjCharacter_eval_conj_or_norm_one`: if `z ∈ Z(k)` and `n ∈ G(k)` satisfy `z n z = n`,
  then the value `y` of `conjCharacter` at `z` satisfies `σ(y) = y` or `σ(y) y = 1`. The
  matrix lemmas `exists_mul_last_eq_one` and `last_conj_of_mul_last_eq_one` (module
  `Langlands.GroupScheme.Examples.HermitianRootDiagonalPoints`) give this for the diagonal
  matrix of `z`.
* `conjCharacter_eval_extend_map`: on points of `S(k)`, `conjCharacter` is the scalar extension
  of the character `conjRoot e` of `S` (`characterRestrict_conjCharacter`).

In the namespace `Langlands.Geometry.Building.AlgebraicSU3RootCoordinates`:

* `diagonalRootScalar_of_bar_eq`: a unit `t` of `C.extension` fixed by the conjugation over
  `C.base` has `diagonalRootScalar t = t`. `bar_algebraMap`: the image of `k` is fixed.
* `conjCharacter_eval_corootPoint_algebraMap`: for `c ∈ k^×`, the value of `conjCharacter` at
  the coroot point `C.corootPoint c` is `c`. The coroot point of `c` is the image of a point
  `s ∈ S(k)` (`exists_map_eq_corootPoint`). Evaluating the positive root character of `C` at it
  (`rationalCharacterEval_extend_map`, `character_corootPoint`) shows that `conjRoot e` takes
  the value `c` at `s`. Then `conjCharacter_eval_extend_map` applies.
* `corootPoint_mul_weyl_mul_corootPoint`: for `t` fixed by the conjugation, the coroot point
  `z_t` and the Weyl point `n` satisfy `z_t n z_t = n` (`map_corootPoint` and
  `SU3Root.diagonal_mul_weylElement_mul_diagonal`).
* `mem_range_of_conjCharacter_eval_fixed`: if `a ∈ C.base^×` and the value `y_a` of
  `conjCharacter` at the coroot point of `a` is fixed by `σ`, then `a` lies in the image of `k`.
* `algebraMap_base_surjective`: if `k` has a unit `c` with `c² ≠ 1`, then
  `algebraMap k C.base` is surjective.

## Proof of `algebraMap_base_surjective`

Let `a ∈ C.base^×` and let `y_a` be the value of `conjCharacter` at the coroot point `z_a` of
`a`. Since `a` is fixed by the conjugation of `C.extension/C.base`, `z_a n z_a = n` for the
Weyl point `n`. So `σ(y_a) = y_a` or `σ(y_a) y_a = 1`.

* If `σ(y_a) = y_a`, then `y_a = c'` for some `c' ∈ k^×`
  (`exists_algebraMap_eq_of_conjugation_eq`). The coroot point of `c'` has the same value of
  `conjCharacter`, so it equals `z_a` by injectivity. The positive root character of `C` takes
  the value `diagonalRootScalar t = t` at the coroot point of a fixed unit `t`
  (`character_corootPoint`, `diagonalRootScalar_of_bar_eq`). Comparing at `z_a` gives
  `a = c'`.
* If `σ(y_a) y_a = 1`, consider `a c` for the given unit `c`. Its value is `y_a c`, because the
  coroot point is multiplicative and `conjCharacter` takes the value `c` at the coroot point of
  `c`. If `σ(y_a c) = y_a c`, the first case gives `a c = d` with `d ∈ k`, and `a = d / c`.
  Otherwise `σ(y_a c) · y_a c = 1`, which gives `c² = 1`, contrary to the choice of `c`.

The proof uses no valuation. The hypothesis on `c` holds for every field with more than three
elements, in particular for every nonarchimedean local field.

The module sets `backward.isDefEq.respectTransparency` to `false`, as the module
`Langlands.Geometry.Building.SU3Regression.CentralizerNormValues` does.

## Provenance

KP §2.7 (printed pp. 108–110) describe the quasi-split `SU_3` of `L/k` in matrix coordinates. The
root group `U_a` is parametrized by KP's group `U_{L/k}` of pairs `(u, v) ∈ L²` with
`v + v̄ = u ū` (Fact 2.7.1). The Library's rank-one coordinates are abstract: they come with
their own tower `C.base ⊂ C.extension`. This module recovers `C.base = k` from the values of
`conjCharacter` on the centralizer `Z(k)` and on the coroot points of `C`. The argument is internal to the Library and is not
taken from KP. It also uses the antidiagonal Weyl element of KP §2.7.

## Sources

- Tasho Kaletha and Gopal Prasad, *Bruhat–Tits Theory: A New Approach*, Cambridge University
  Press, 2023 (`kaletha-prasad-2023-bruhat-tits-new-approach`): §2.7, the quasi-split unitary
  group in three variables, (2.7.2) and Fact 2.7.1 (printed pp. 108–110).
