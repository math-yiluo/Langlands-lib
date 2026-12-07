# Placewise scalar matrices in the highest weight model

The module `Langlands.Representation.GLHighestWeight.PlaceScalar` computes how a family of scalar matrices, one scalar `t i` at each place `i`, acts in the polynomial highest weight model `hwEval e` and in its determinant twist `hwTwist e c` (module `Langlands.Representation.GLHighestWeight.DeterminantTwist`). The answer is multiplication by `∏ i, t i ^ k i`. The exponent `k i` is the total degree of the highest weight polynomial in the variables of the place `i`, plus `n · c i` from the determinant twist. This is the statement that the centre of the product of the groups `GL_n` acts on an irreducible polynomial representation through a character whose exponents are the degrees of homogeneity, place by place. The Library's `hwTwist_scalar` treats one common scalar at all places. The proofs are written for this module.

Throughout, `I` is a finite type with decidable equality, `n : ℕ`, and `e : I → Fin n → ℕ` is the exponent datum of the model. The highest weight polynomial `hwPoly L e` is the product over places `i` and sizes `m` of the leading `(m + 1)`-minors at place `i`, raised to the power `e i m`.

## Degree at one place

- `placeWeight i₀ : I → Fin n → ℤ` is the column weight that is `1` on every column at the place `i₀` and `0` at the other places. Through the Library's `colWeight`, it gives each variable `X (i, a, b)` the weight `1` if `i = i₀` and `0` otherwise. A polynomial homogeneous of degree `D` for this grading is homogeneous of degree `D` in the variables at the place `i₀`.
- `hwPlaceDegree e i₀ : ℤ` is `∑ m : Fin n, e i₀ m · (m + 1)`, written as `∑ m, e i₀ m • ∑ _c : Fin (m + 1), 1`. The `(m + 1)`-minor at `i₀` has degree `m + 1` in the variables at `i₀`, so this is the degree of `hwPoly L e` in those variables.
- `isWeightedHomogeneous_hwPoly_place`: over a field `L`, `hwPoly L e` is homogeneous of degree `hwPlaceDegree e i₀` for `colWeight (placeWeight i₀)`. This is the Library's `isWeightedHomogeneous_hwPoly` for the weight `placeWeight i₀`. The terms at the places `i ≠ i₀` vanish, and the term at `i₀` is `hwPlaceDegree e i₀`.
- `isWeightedHomogeneous_place_of_mem_lieSpan`: every element of the Lie span `lieSpan L e` is homogeneous of the same degree. By `lieSpan_le` it suffices that the homogeneous polynomials of this degree form a submodule containing `hwPoly L e` and stable under the derivations `der Z`. Stability: `der Z` is a linear combination of the derivations `der (unit i a b)` (`der_eq_sum_unit`). The Library's `isWeightedHomogeneous_der_unit` says that `der (unit i a b)` shifts the degree by `placeWeight i₀ i a - placeWeight i₀ i b`, and this difference is `0` because `placeWeight i₀` does not depend on the column.

## Evaluation at a placewise scalar

In this section `S` is a commutative `ℚ`-algebra. The Library's substitution `subst g` replaces each variable `X (i, r, b)` by `∑ a, X (i, r, a) · g i a b`, the `(r, b)` entry of the matrix product of the variables at the place `i` with `g i`.

- `subst_pi_smul_one_monomial`: for `s : I → S`, substituting the placewise scalar matrices `s i • 1` multiplies the monomial `monomial d r` by `∏ v, s v.1 ^ d v` (written `d.prod fun v k => s v.1 ^ k`). The proof is an induction on the exponent vector `d`. For `d = single v k + d'`, the substitution sends `X v` to `X v · s i`, because only the diagonal term `a = b` of `∑ a, X (i, r, a) · (s i • 1) a b` survives. The product over `d` then splits by `Finsupp.prod_add_index'` and `Finsupp.prod_single_index`.
- `subst_piScalar_of_isWeightedHomogeneous`: let `s : I → S`, and let `q` be homogeneous of degree `D i` for `colWeight (placeWeight i)`, for every place `i`. Then substituting the placewise scalar matrices `s i • 1` multiplies `q` by `∏ i, s i ^ (D i).toNat`. By the previous statement each monomial `d` in the support of `q` is multiplied by `∏ v ∈ d.support, s v.1 ^ d v`. Grouping the variables by place (`Finset.prod_comm`) rewrites this as `∏ i, s i ^ (∑ v ∈ d.support with v.1 = i, d v)`. The inner sum is the weight of `d` for `colWeight (placeWeight i)`, which is `D i` by homogeneity.
- `hwEval_piScalar`: `hwEval e (fun i => s i • 1) = (∏ i, s i ^ (hwPlaceDegree e i).toNat) • 1`. The Library's `subst_basisPolyS` expresses the substitution of `g` in the basis polynomial `basisPolyS e S l` as `∑ j, hwEval e g j l • basisPolyS e S j`. The basis polynomial is the image over `S` of an element of `lieSpan ℚ e` (`basisPoly_mem`), so it is homogeneous of degree `hwPlaceDegree e i` at every place `i`. By the previous statement the substitution is `(∏ i, s i ^ (hwPlaceDegree e i).toNat) • basisPolyS e S l`. The Library's `eq_of_sum_eq` compares the coefficients in the basis, which gives the entries of `hwEval e g`.

## The determinant twist

Let `c : I → ℤ` be the determinant exponents of `hwTwist e c`.

- `hwTwistPlaceDegree e c i₀ : ℤ` is `(hwPlaceDegree e i₀).toNat + n · c i₀`.
- `hwTwist_piScalar`: for units `t : I → Sˣ`, `hwTwist e c` sends the family of scalar matrices `scalar (Fin n) (t i)` to the scalar matrix `scalar (Fin (hwDim e)) (∏ i, t i ^ hwTwistPlaceDegree e c i)`. The value of `hwTwist e c g` is `(∏ i, det (g i) ^ c i) • hwEval e g`. Here `det (t i • 1) ^ c i = t i ^ (n · c i)`, and the polynomial part is `hwEval_piScalar`. The two powers of `t i` combine by `zpow_add`, place by place.
