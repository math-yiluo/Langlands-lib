# Left translation of intertwining integrals by target Levi points

This module computes how the intertwining integral
`I(φ, λ)(g) = ∫_{(V(F) ∩ wU(𝔸)w⁻¹) \ V(𝔸)} φ_λ(w⁻¹ v g) dv`
(`IsIwasawaCompact.intertwiningIntegral`) behaves under left translation by a point of the target
Levi, and deduces how polynomials in left translations pass through it. The results are used in
the formal proof of the difference-operator argument of J. Bernstein and E. Lapid, *On the
meromorphic continuation of Eisenstein series*, J. Amer. Math. Soc. 37 (2024), §8.5, pp. 224–225.

## Setting

`G` is an affine group scheme locally of finite type over a number field `F`; `p : P → G` is a closed
immersion with `P` affine, and `q : Q → G`, `l : M → P`, `l' : M' → Q`, `iU : U → P`, `iV : V → Q` are
homomorphisms, with `V` an affine scheme whose structure morphism is affine and locally of finite
type, and `iV ≫ q` a closed immersion. `IsIwasawaCompact p K` means that the subgroup `K` of `G(𝔸)`
is compact and `P(𝔸) K = G(𝔸)`.
A rational point `w` of `G` and a homomorphism `c : M' → M` form a Weyl conjugation
(`IsWeylConjugation p l q l' w c`): `c` is an isomorphism and `c ≫ l ≫ p` is `l' ≫ q` followed by
the inverse of the inner automorphism of `w`. For `m ∈ M'(𝔸)` write `t` for the image of `m` in
`G(𝔸)` under `l' ≫ q`, and `x` for the image of `c(m)` in `P(𝔸)` under `l`; the image of `x` in
`G(𝔸)` is `w⁻¹ t w`. The notation `x^λ` is `parameterPower F P λ x`, and `L_y φ = φ(y ·)`.

## Main results

- `IsIwasawaCompact.exists_intertwiningIntegral_leviTranslate`. Hypotheses: `(w, c)` is a Weyl
  conjugation; the images of `iU` in `P` and of `iV` in `Q` are normal subgroup functors; `iU ≫ p`
  is a closed subgroup of `G`; `U` is unipotent; `V` is smooth, connected and unipotent. Then for
  every `m ∈ M'(𝔸)` there is a constant `κ ≠ 0` such that for every subgroup `K` with
  `IsIwasawaCompact p K`, every continuous `φ` that is left invariant under the image of `U(𝔸)`,
  every parameter `λ` of `P`, every `k ∈ ℕ` and every `g`,
  `I(φ, λ)(tᵏ g) = (κ x^λ)ᵏ I(L_{p(x)ᵏ} φ, λ)(g)`,
  and the integrand of the left side at `tᵏ g` is integrable if and only if the integrand of the
  right side at `g` is.
- `aeval_comp_leftTranslationEnd_apply`: for a group `Γ`, `t ∈ Γ`, a complex polynomial `D`, a
  scalar `a` and `Ψ : Γ → ℂ`, the polynomial `D(aX)` evaluated at the left translation
  `leftTranslationEnd t` satisfies `(D(a T_t)Ψ)(y) = ∑_{k ≤ deg D} D_k aᵏ Ψ(tᵏ y)`.
- `aeval_comp_leftTranslationEnd_eq_zero_of_integral`: let `c ≠ 0`, let `meas` be a measure on a
  measurable space `Ω` and `f : ℕ → Γ → Ω → ℂ`. If `Ψ(tᵏ g) = cᵏ ∫ f k g` for all `k` and `g`, every
  `f k g` is integrable, and `∑_{k ≤ deg D} D_k f k g ω = 0` for all `g` and `ω`, then `D(c⁻¹ X)`
  evaluated at `leftTranslationEnd t` annihilates `Ψ`.
- `IsIwasawaCompact.exists_aeval_intertwiningIntegral_eq_zero`. Under the hypotheses of the first
  result, for every `m ∈ M'(𝔸)` there is a constant `κ ≠ 0` such that for every `K` with
  `IsIwasawaCompact p K`, every continuous `φ` left invariant under the image of `U(𝔸)`, every
  polynomial `D` with `IsTranslationPolynomialSolution (p(x)) D φ` (that is,
  `∑_{k ≤ deg D} D_k φ(p(x)ᵏ g) = 0` for all `g`), and every parameter `λ` such that the
  intertwining integrand of `φ` at `λ` is integrable for every `g`, the polynomial
  `D((κ x^λ)⁻¹ X)` evaluated at `leftTranslationEnd t` annihilates `g ↦ I(φ, λ)(g)`.

## Proof

For the first result, `EisensteinConstantTerm.conjAdelic` gives, for each `m`, the automorphism
`α(m)` of the adelic points `V(𝔸)` of the image of `iV ≫ q` given by conjugation by the image of
`m` in `G(𝔸)`. By `conjAdelic_mem_intertwiningAdelicStabilizer_iff` it preserves the subgroup
`intertwiningAdelicStabilizer p iU (iV ≫ q) w` of `V(𝔸)`, which is closed by
`intertwiningStabilizer`; write `α_H(m)` for the restricted automorphism. The constant is
`κ(m) = mulEquivHaarChar (α(m)) / mulEquivHaarChar (α_H(m))`, a quotient of positive reals. The
maps `m ↦ α(m)` and `m ↦ α_H(m)` are multiplicative and send `1` to the identity, so by
`mulEquivHaarChar_trans` and `mulEquivHaarChar_refl` one has `κ(m m') = κ(m) κ(m')` and
`κ(1) = 1`, hence `κ(mᵏ) = κ(m)ᵏ` by induction on `k`.

The Library theorem `intertwiningIntegralConjugation`, applied to the element `tᵏ`, the image of
`mᵏ`, and to `α(mᵏ)`, states that `I(φ, λ)(tᵏ g)` is `κ(mᵏ)` times the integral over the same
quotient and measure of `v ↦ φ_λ(w⁻¹ tᵏ v g)`, and that the two integrands are integrable
together. (Conjugation by `tᵏ` need not preserve the rational subgroup `V(F) ∩ wU(𝔸)w⁻¹`
defining the quotient; the Library theorem is stated for automorphisms preserving the closed
adelic stabilizer, which is the hypothesis verified above.) By `IsWeylConjugation.adelic_comp_eq`, `p(xᵏ) = w⁻¹ tᵏ w`, so
`w⁻¹ tᵏ y = p(xᵏ) w⁻¹ y`; by `IsIwasawaCompact.heightPower_map_mul` and multiplicativity of the
parameter character, `φ_λ(p(xᵏ) z) = (x^λ)ᵏ (L_{p(x)ᵏ} φ)_λ(z)`. The moved integrand is therefore
`(x^λ)ᵏ` times the intertwining integrand of `L_{p(x)ᵏ} φ` at `g`; pulling the nonzero constant
out of the integral and out of the integrability statement gives both conclusions.

`aeval_comp_leftTranslationEnd_apply` expands `aeval` as a sum over the coefficients and uses
`leftTranslationEnd_pow_apply`. For `aeval_comp_leftTranslationEnd_eq_zero_of_integral`, that
expansion and the hypothesis on `Ψ` give
`(D(c⁻¹ T_t)Ψ)(y) = ∑_k ∫ D_k f k y = ∫ ∑_k D_k f k y`, by linearity of the integral for
integrable functions, and the integrand vanishes identically.

The last result applies this to the measure `intertwiningMeasure`, the constant `κ x^λ`, the
function `Ψ = I(φ, λ)` and the integrands `f k g` of `L_{p(x)ᵏ} φ` at `g`. The first result
supplies the identity for `Ψ(tᵏ g)` and transfers integrability from the integrand of `φ` at
`tᵏ g`, which holds by hypothesis. The pointwise vanishing is the hypothesis on `D` at the point
`w⁻¹ v g`, multiplied by the height factor common to all `k`.
