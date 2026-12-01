# Reduction of the middle-degree normalization to the extension of coefficients

Module `Langlands.Galois.HarrisMiddleDegreeNormalizationReductionProof`, namespace
`Langlands.GaloisRepresentation`. It proves `HarrisMiddleDegreeNormalizationReductionStatement`
of [`HarrisMiddleDegreeNormalizationStatement`](HarrisMiddleDegreeNormalizationStatement.md)
at its published universe parameters and with no added hypothesis.

```lean
theorem harrisMiddleDegreeNormalizationReduction :
    HarrisMiddleDegreeNormalizationReductionStatement.{uV, uW, uA}
```

The statement, as published: `GaloisCoefficientExtensionStatement.{0, 0, 0, uA, uV}`
implies `HarrisMiddleDegreeNormalizationStatement.{uV, uW, uA}`. The second is described in
full on the statement page: from a CM field `E`, a cuspidal class `c` of `GL_{r+1}` with a
spectrum `s`, `j : K → ℂ`, an algebraic Hecke character `μ`, `ιℓ : ℂ ≅ ℚ̄_ℓ`, a continuous
`f : K_λ → ℚ̄_ℓ` with `f = ιℓ ∘ j` on `K`, `a > 0` and `W : Objects E K_λ` whose Euler
polynomial at almost every `w ∉ s.exceptional` is `rev(P^a)` for a `P ∈ K[X]` with
`j`-roots `q_w^{r/2} μ_w(ϖ) tᵢ` for every uniformizer `ϖ`, it produces
`R : Objects E ℚ̄_ℓ` of dimension `a (r + 1)` with
`IsClozelAssociatedAt.{0, 0, uV, uW} c ιℓ R a`. The module does not use the proof of the
coefficient extension; it takes the statement as its premise.

## Helper results (namespace `MiddleDegreeNormalization`)

Polynomials over a field `F`:

- `reverse_one`, `reverse_multiset_prod` (reversal is multiplicative on finite products, by
  `reverse_mul_of_domain`), `reverse_pow`, `reverse_X_sub_C` (`rev(X - z) = 1 - z X`), and
  `reverse_map` (reversal commutes with a ring homomorphism out of a field into a nontrivial
  semiring, which is injective and so preserves degrees).
- `reverse_pow_comp_eq`, the identity at a good place: if `Q ∈ ℂ[X]` has roots
  `c m t` for `t` in a multiset `T` of units, `m ≠ 0`, and `lc(Q)^a = 1`, then
  `rev(Q^a)(m⁻¹ X) = (∏_{t ∈ T} (1 - t · c X))^a`. Proof: `ℂ` is algebraically closed, so
  `Q = lc(Q) ∏ (X - c m t)` (`C_leadingCoeff_mul_prod_multiset_X_sub_C`); hence
  `rev(Q) = lc(Q) ∏ (1 - c m t X)`, and raising to the power `a` and substituting
  `m⁻¹ X` gives the claim.
- `clozelEulerPolynomial_eq`: for eigenvalues `t` of size `r + 1`,
  `clozelEulerPolynomial t 1 q` is `∏ (1 - tᵢ X)` with the variable scaled by `q^{r/2}`,
  since `((r + 1) - 1)/2 = r/2`.
- `natDegree_map_clozelEulerPolynomial_pow`: for `q ≠ 0` the image of
  `clozelEulerPolynomial t 1 q ^ a` under a ring homomorphism from `ℂ` into a field has
  degree `a (r + 1)`.
- `residueCardinality_ne_zero`: the residue cardinality `q_w` of a finite place is the
  absolute norm of a nonzero ideal, hence nonzero.

Characters:

- `transportedInverse f ψ : Gal(Ē/E) →* Mˣ` is `g ↦ f(ψ(g)⁻¹)` for a `λ`-adic character
  `ψ` and a ring homomorphism `f` of the coefficient completion into `M`;
  `transportedInverse_apply` computes it and `continuous_transportedInverse` proves it
  continuous when `f` is (inversion is continuous on units, `Units.continuous_coe_inv`).

The Euler polynomial at one place, `hasEulerPolynomialAt_twist`: let `B` over `ℚ̄_ℓ`
have Euler polynomial `f(rev((P^a) in K_λ[X]))` at `w`, where the roots of `j(P)` are
`c m t` for `t ∈ T` and `m ≠ 0`, and let `χ` be a continuous `ℚ̄_ℓ^×`-valued character,
trivial on the inertia group at `w` and with value `ιℓ(m)⁻¹` at every lift of geometric
Frobenius at `w`. Then `twist χ B` has Euler polynomial
`ιℓ((∏_{t ∈ T} (1 - t · c X))^a)` at `w`. Proof:

1. `f(rev((P^a) in K_λ[X])) = ιℓ(rev(j(P)^a))`, by `reverse_map` and `f = ιℓ ∘ j` on `K`.
2. The Euler polynomial has constant coefficient `1` (`eulerPolynomial_coeff_zero`), and
   the constant coefficient of `rev(j(P)^a)` is `lc(j(P))^a`; since `ιℓ` is injective,
   `lc(j(P))^a = 1`.
3. `twist χ B` is unramified at `w` (`isUnramifiedAt_twist`), and its Euler polynomial at a
   lift `g` is that of `B` with the variable scaled by `χ(g)` (`eulerPolynomial_pullback`,
   `eulerPolynomial_twist`), that is `ιℓ(rev(j(P)^a))(ιℓ(m)⁻¹ X) = ιℓ(rev(j(P)^a)(m⁻¹ X))`,
   which `reverse_pow_comp_eq` evaluates.

## The proof of the reduction

Assume the coefficient extension and the data of the normalization.

1. **A `ℚ̄_ℓ`-valued avatar of `μ`.** `algebraicHeckeCharacterAvatar.{0, 0} E μ hμ` gives
   a number field `L'` with `ι' : L' → ℂ`, a finite set `S` of finite places of `E`, values
   `av w ∈ L'^×` and `λ'`-adic characters `ψ λ'` with `IsUniformHeckeAvatar ι' μ S av ψ`.
   `exists_compatibleCoefficientCompletionEmbedding ℓ ιℓ⁻¹ ι'` gives a place `λ'` of `L'`
   with residue characteristic `ℓ` and a continuous `f' : L'_{λ'} → ℚ̄_ℓ` with
   `ιℓ⁻¹(f'(x)) = ι'(x)` on `L'`.
2. **Extension of coefficients.** The premise applied to `W` and `f` gives `B` over `ℚ̄_ℓ`
   (carrier universe `uV`) whose Euler polynomial is `f(Q)` wherever that of `W` is `Q`.
3. **Twist.** Let `χ = transportedInverse f' (ψ λ')` and `R = twist χ B`.

At every finite place `w` outside a finite set, namely where the hypothesis on `W` holds,
`w ∉ S`, and the residue characteristic of `w` is not `ℓ` (only finitely many places
have residue characteristic `ℓ`, `finite_setOf_residueCharacteristic_eq`), and for every
`w ∉ s.exceptional`: the hypothesis gives `P`; the avatar gives a uniformizer `π` of `E_w`
with `μ_w(π) = ι'(av w)`, and, since the residue characteristics of `w` and `λ'` differ,
`ψ λ'` is trivial on inertia at `w` with value `av w` at every lift of geometric Frobenius.
Hence `χ` is trivial on inertia at `w` and its value at a geometric Frobenius lift is
`f'(av w)⁻¹ = ιℓ(ι'(av w))⁻¹ = ιℓ(μ_w(π))⁻¹`. The hypothesis on the roots of `j(P)` is
used at this uniformizer `π` only, with `c = q_w^{r/2}`, `m = μ_w(π)` (a unit, so nonzero)
and `T` the eigenvalues `s.eigenvalues w`. `hasEulerPolynomialAt_twist` and
`clozelEulerPolynomial_eq` then give that `R` has Euler polynomial
`ιℓ(clozelEulerPolynomial(s.eigenvalues w, 1, q_w)^a)` at `w`. With `s' = s` and `hs`,
this is `IsClozelAssociatedAt.{0, 0, uV, uW} c ιℓ R a`.

The dimension. Finite places of a number field form an infinite set
(`numberField_finitePlaces_infinite`), so some `w` lies both in the cofinite set above and
outside the finite set `s.exceptional`. The Euler polynomial of `R` at a geometric Frobenius
lift there has degree `dim R` (`eulerPolynomial_natDegree`: the action is invertible), and by
`natDegree_map_clozelEulerPolynomial_pow` with `q_w ≠ 0` its degree is `a (r + 1)`. The
hypothesis `a > 0` is not used.

## Comparison with the source

This follows Clozel, *Représentations galoisiennes associées aux représentations
automorphes autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), printed p. 142, where the
compatible system of Théorème 5.3 is the middle-degree cohomology `W^{n-1}` twisted by the
abelian character `α_E` of (5.31) (printed p. 141), seen as a Galois character by class
field theory, with the coefficient field enlarged by its values. Here the coefficient field
is enlarged all the way to `ℚ̄_ℓ` by the coefficient extension, and the correcting
character is the inverse `ℓ`-adic avatar of `μ`: in the Library's convention the avatar of
`μ` takes the value `μ_w(ϖ)` at geometric Frobenius, so its inverse removes the factor
`μ_w(ϖ)` from the Frobenius eigenvalues. Where the statement page derives the dimension
from the equality of Euler polynomials of `W`, the proof reads it off the Euler polynomial
of `R` at one good place.

Lean reports that `harrisMiddleDegreeNormalizationReduction` depends on the axioms
`propext`, `Classical.choice` and `Quot.sound` only.
