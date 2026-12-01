# The positive part of a sequence that is eventually an orbit coefficient

Module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.SpectralPositivePartIdentification`,
namespace `Langlands.HarishChandraSchwartz`.

Let `s` be a function on `ℤ` (written multiplicatively, `Multiplicative ℤ`) that is finite
under translation, and suppose that `s(k) = ℓ(Tᵏ y)` for all large `k`. Here `T` is an
endomorphism of a finite-dimensional complex space `W`, `ℓ` is a linear form and `y ∈ W`.
The module identifies the positive part of `s` on the right half-line `k ≥ dim W`. The
positive part `positivePart (MonoidHom.id _) s` is `s` minus its weak part, and the weak
part is its component on the generalized eigenspaces of translation with exponents of
modulus one (module `RationalOrbitPositiveConstantTerm`).

## Definitions

- `Langlands.Analysis.seqShift : Module.End ℂ (ℕ → ℂ)`: the forward shift `e ↦ (k ↦ e(k + 1))`.
- `tailSeq k₀ : (Multiplicative ℤ → ℂ) →ₗ[ℂ] (ℕ → ℂ)`: reading a function on `ℤ` on the
  integers `k₀ + k`, `k ∈ ℕ`.
- `orbitSeq T ℓ k₀ : W →ₗ[ℂ] (ℕ → ℂ)`: `x ↦ (k ↦ ℓ(T^{k₀ + k} x))`.

These are auxiliary linear maps used in the proof.

## Results

- `seqShift_apply`, `seqShift_pow_apply`: `(seqShiftⁱ e)(k) = e(k + i)`.
- `aeval_seqShift_apply p e k`: `p(seqShift) e` at `k` is `∑_{i ≤ deg p} pᵢ e(k + i)`.
- `comp_aeval_of_comp_eq Φ S T h`: a linear map `Φ` with `Φ ∘ S = T ∘ Φ` satisfies
  `Φ ∘ p(S) = p(T) ∘ Φ` for every polynomial `p`.
- `tailSeq_apply`, `tailSeq_comp k₀`: `tailSeq k₀` turns right translation by the generator
  `1` of `ℤ` into `seqShift`.
- `orbitSeq_apply`, `orbitSeq_comp T ℓ k₀`: `orbitSeq T ℓ k₀ ∘ T = seqShift ∘ orbitSeq T ℓ k₀`.
- `eq_zero_of_aeval_seqShift_of_tail q hq h k₀ ht` (backward uniqueness). If
  `q(seqShift) d = 0` with `q(0) ≠ 0` and `d(k) = 0` for `k ≥ k₀`, then `d = 0`.
- `isCoprime_prod_X_sub_C h`: products of linear factors `X - z` over two multisets with no
  common element are coprime.
- `exists_positivePart_eq_of_tail T ℓ y hs k₀ htail` (main result). Let `s` be right finite
  for the translations of `ℤ`, with `s(k) = ℓ(Tᵏ y)` for every natural `k ≥ k₀`. Write
  `p_w` and `p_s` for the products of `X - z` over the roots `z` of the characteristic
  polynomial of `T`, counted with multiplicity, with `|z| = 1` and with `|z| ≠ 1`
  respectively. Then there are `y_w, y_s ∈ W` with `y = y_w + y_s`, `p_w(T) y_w = 0`,
  `p_s(T) y_s = 0`, and

  `positivePart (MonoidHom.id _) s (ofAdd k) = ℓ(Tᵏ y_s)` for every natural `k ≥ dim W`.

## Proof of the main result

Let `p` be the characteristic polynomial of `T`. Over `ℂ` it splits, so `p = p_w p_s`. The
factors are coprime (`isCoprime_prod_X_sub_C`); choose `a, b` with `a p_w + b p_s = 1` and
put `y_w = (b p_s)(T) y`, `y_s = (a p_w)(T) y`. Then `y = y_w + y_s`, and Cayley–Hamilton
(`LinearMap.aeval_self_charpoly`) gives `p_w(T) y_w = 0` and `p_s(T) y_s = 0`.

Let `S` be right translation by the generator of `ℤ`. The function `p(S) s` is right finite
(`isRightFinite_aeval`, module `WeakPartRecurrence`). For `n ≥ k₀` its value at `n` is
`ℓ(Tⁿ p(T) y) = 0`, by `comp_aeval_of_comp_eq` applied to `tailSeq` and `orbitSeq`. A
right-finite function on `ℤ` that vanishes on a right half-line is zero
(`eq_zero_of_isRightFinite_of_tail`, module `WeakPartRecurrence`), so `p(S) s = 0`. By
`aeval_weakPart_positivePart_eq_zero` (module `WeakPartRecurrence`), `p_w(S)` kills the weak
part `s_w` of `s` and `p_s(S)` kills its positive part `s_p`.

Read on `k ≥ k₀`, the sequence `e = tailSeq k₀ s_p - orbitSeq T ℓ k₀ y_s` equals
`orbitSeq T ℓ k₀ y_w - tailSeq k₀ s_w`, because `s_w + s_p = s` and `y = y_w + y_s`. The first
expression shows `p_s(seqShift) e = 0` and the second `p_w(seqShift) e = 0`. Since
`a p_w + b p_s = 1`, `e = 0`. Thus `s_p(k) = ℓ(Tᵏ y_s)` for `k ≥ k₀`.

To extend this down to `k ≥ dim W`, write `p_s = X^m p_s'`, where `m` is the multiplicity of
the root `0` and `p_s'(0) ≠ 0`; note `m ≤ deg p = dim W`. Write `S = seqShift` and
`d(k) = s_p(k) - ℓ(Tᵏ y_s)` for `k ∈ ℕ`, so that `p_s(S) d = 0` (as for the first expression of
`e` above, with `0` in place of `k₀`). The shifted sequence `Sᵐ d`, that is `k ↦ s_p(m + k) - ℓ(T^{m+k} y_s)`,
satisfies `p_s'(S)(Sᵐ d) = p_s(S) d = 0`. It vanishes on a right half-line by the previous
step. Backward uniqueness (`eq_zero_of_aeval_seqShift_of_tail`) shows that `Sᵐ d = 0`, that is
`s_p(k) = ℓ(Tᵏ y_s)` for every `k ≥ m`, in particular for `k ≥ dim W`.

## Provenance

Internal. The positive part is Waldspurger's `φ⁺ = φ - φʷ` of §VI.2 (J.-L. Waldspurger, La
formule de Plancherel pour les groupes p-adiques, d'après Harish-Chandra, J. Inst. Math.
Jussieu 2 (2003), 235–333, p. 299). The result is used for the bound (4) in the proof of
Proposition VI.4.1 (p. 308). There the normalized constant term along the powers of a
contracting central element `a` is, from some point on, a coefficient of the compressed action
of `a` on a finite-dimensional space of fixed vectors, divided by `c₀ᵏ` at the `k`-th power,
where `c₀` is the square root of the modulus at `a`. So the operator `T` of this module is the
compression divided by `c₀` (display before (3), p. 307; constant terms: Proposition I.4.3,
p. 245, and Proposition I.6.2, pp. 249–250). The
argument is elementary linear algebra: Cayley–Hamilton, the Bezout identity for coprime
polynomials, and a recurrence run backwards using a nonzero constant coefficient.
