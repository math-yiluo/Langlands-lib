# Norm values of a character of the centralizer of the split torus of `SU_3`

Let `L/k` be a separable quadratic extension with conjugation `σ`, and let
`G = HermitianRoot.SchemeModel.groupScheme k L H w hw` be the weighted Hermitian `SU_3`. Let
`i : S ⟶ G` be a torus with a `CentralizerDatum` `Z` (a representative `Z.j : Z.Z ⟶ G` of its
centralizer, with `Z.s ≫ Z.j = i`). Suppose that `S` is conjugate to the split diagonal torus:
`g ∈ G(k)` and an isomorphism `e : S ≅ G_m` satisfy `i ≫ inn(g) = e ≫ cocharacter`, as
`maximalSplitTorusConjugacy` provides.

This module transports the character of the module
`Langlands.GroupScheme.Examples.HermitianRootCentralizerCharacter` to `Z` along conjugation
by `g`. It proves the three properties of its values used for the affine roots of `SU_3`.

## Declarations

In namespace `Langlands.GroupScheme.HermitianRoot.SchemeModel`:

* `algebraMap_norm_eq_mul_conjugation`: `N_{L/k}(x) = x σ(x)` in `L`.
* `exists_norm_eq_sq_of_conj`: if `x ∈ L^×` satisfies `σ(x) = x` or `σ(x) x = 1`, then
  `N_{L/k}(x)` is the square of a unit of `k`.
* `isRepresentedBy_conj Z g e he`: `Z.j ≫ inn(g)` represents the centralizer of the split
  diagonal cocharacter.
* `comp_conj_eq`: `Z.s ≫ Z.j ≫ inn(g) = e ≫ cocharacter`.
* `conjCharacter Z g e he`: the character `centralizerCharacter` of `Z_L` for the
  representative `Z.j ≫ inn(g)`.
* `conjRoot e`: the character `-e` of `S`, that is, `s ↦ e(s)⁻¹`, where `e : S ≅ G_m` is
  composed with inversion on `G_m`.
* `characterRestrict_conjCharacter`: the restriction of `conjCharacter` along the base change
  of `Z.s` is the base change of `conjRoot e`. This is the hypothesis of
  `IntegerValuation.characterNormOrder_eq_eval`.
* `map_conj`: the image of `z` under `Z.j ≫ inn(g)` is `g j(z) g⁻¹`.
* `conjCharacter_eval`: the value of `conjCharacter` at `z_L` is the last diagonal entry of the
  matrix of `g j(z) g⁻¹`.
* `exists_norm_conjCharacter_eq_sq`: if `j(z) n j(z) = n` for some `n ∈ G(k)`, the norm of the
  value of `conjCharacter` at `z_L` is a square in `k^×`.
* `exists_conjCharacter_eval_eq`: every `y ∈ L^×` is the value of `conjCharacter` at `z_L` for
  some `z ∈ Z(k)`.

## Proofs

`algebraMap_norm_eq_mul_conjugation` is `Algebra.norm_eq_prod_automorphisms` with the two
automorphisms `1` and `σ` (`SU3Root.quadratic_aut_univ`). In `exists_norm_eq_sq_of_conj`, a
fixed element is `algebraMap k L c` (`SU3Root.exists_algebraMap_eq_of_conjugation_eq`), whose
norm is `c²` (`Algebra.norm_algebraMap`, `[L : k] = 2`). An element with `σ(x) x = 1` has norm
`1 = 1²`.

`isRepresentedBy_conj` is `SubgroupFunctor.IsRepresentedBy.torusCentralizer_of_iso_square`
for the square `i ≫ inn(g) = e ≫ cocharacter`. `characterRestrict_conjCharacter` is
`characterRestrict_centralizerCharacter` with `comp_conj_eq`. `map_conj` is
`comp_innerIso_hom` at the base test, where the constant point of `g` is `g`
(`constantPoint_self`).

For `exists_norm_conjCharacter_eq_sq`, put `P = g j(z) g⁻¹` and `N = g n g⁻¹`, so
`P N P = N`. The matrix of `P` is diagonal (`rationalMatrix_map_eq_diagonal`) and preserves the
form. `exists_mul_last_eq_one` and `last_conj_of_mul_last_eq_one` (module
`HermitianRootDiagonalPoints`) show that its last entry `x` satisfies `σ(x) = x` or
`σ(x) x = 1`. By `rationalMatrix_map_last` this entry is the value of `conjCharacter`.

For `exists_conjCharacter_eval_eq`, the torus point `torusPoint y` with matrix
`diag(σ(y)⁻¹, σ(y) y⁻¹, y)` lies in the centralizer (`torusPoint_mem_torusCentralizer`). The
representative `Z.j ≫ inn(g)` lifts it to `z ∈ Z(k)`
(`SubgroupFunctor.IsRepresentedBy.pointsEquiv`), and the last entry of its matrix is `y`.

This module assembles derived facts about the Library's unitary model, with no literature
assertion of its own. Mathematically, `Z(k) ≅ L^×` through the last diagonal entry `x` of the
conjugated torus. When `z` is conjugate to its inverse, `x` is fixed by `σ` or has norm one, so
`v_k(N(x))` is even.
