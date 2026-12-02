# Isolating one complex place by twists of large weight (statement)

Module `Langlands.Global.RankinSelberg.ComplexWeightTwistIsolationStatement`, namespace
`Langlands.LocalFactor.Archimedean`. It contains one definition and one proposition
definition, and no proof:

- `complexTwistGammaQuotient ds μ`, the archimedean gamma function of the twist of a list of
  characters of `ℂ^×` by one character, without its epsilon factor;
- `ComplexWeightTwistIsolationStatement.{uV}`.

In words: at a complex place, write the characters of a parameter as `z ↦ z^x z̄^y`. The gamma
factors of the twists of a parameter by unitary characters `(z/|z|)^k` of large weight `k`
determine the multiset of the `x` and the multiset of the `y`. They do so even when the
information is only available summed over finitely many complex places, provided the weights
at the other places are at least twice the weight at the chosen place.

## Setting and notation from the Library

- `ComplexCharacterData` (module `Langlands.LocalFactor.ArchimedeanAttachment`): a character
  `χ(z) = (z/|z|)^l |z|^{2t}` of `ℂ^×` with weight `l : ℤ` and exponent `t : ℂ`. Its
  L-factor `ComplexCharacterData.lFactor` is `Γ_ℂ(s + t + |l|/2)`, `Γ_ℂ(s) = 2 (2π)^{−s} Γ(s)`.
  With `x = zExponent = t + l/2` and `y = zBarExponent = t − l/2` (module
  `Langlands.Automorphic.ComplexPlaceParameterWeights`) the character is `z ↦ z^x z̄^y` and
  the L-factor is `Γ_ℂ(s + max(x, y))`.
- `ComplexCharacterData.inv` (module
  `Langlands.Global.RankinSelberg.ComplexPlaceFunctionalEquationReduction`) is the inverse
  character, of weight `−l` and exponent `−t`.
- `complexPairLFactor xs ys` (module `Langlands.LocalFactor.ArchimedeanPairFactor`) is the
  L-factor of the products `x · y` of the members of the two lists, as a `ReciprocalEntire`:
  its `denominator` is the entire function `1 / L(s)`.
- `meromorphicOrderAt f s` is Mathlib's order of `f` at `s`, in `WithTop ℤ`.

## Definition and statement

`complexTwistGammaQuotient ds μ z` is

`(complexPairLFactor ds [μ]).denominator z / (complexPairLFactor (ds.map inv) [μ.inv]).denominator (1 − z)`,

that is `L(1 − z, ds^∨ × μ^∨) / L(z, ds × μ)`. Up to the epsilon factor, which is an
exponential function without zeros, this is the archimedean gamma factor of the twist of
`ds` by `μ`: for the parameter `ds` of a cuspidal realization at a complex place, the
contragredient has the parameter `ds.map inv` up to order
(`ComplexPlaceContragredientParameterStatement`, same module as `inv`).

`ComplexWeightTwistIsolationStatement`: for every finite type `V`, every `v : V` and all
families `A B : V → List ComplexCharacterData`, suppose that for every natural number `N`
there are characters `μ u` (`u ∈ V`) with

- exponent `0` for every `u` (so each `μ u` is `z ↦ (z/|z|)^{k_u}`, unitary),
- weight `k_v ≥ N`,
- weight `k_u ≥ 2 k_v` for every `u ≠ v`,

such that for every `s : ℂ`

`∑ u, meromorphicOrderAt (complexTwistGammaQuotient (A u) (μ u)) s = ∑ u, meromorphicOrderAt (complexTwistGammaQuotient (B u) (μ u)) s`.

Then `(A v).map zExponent` is a permutation of `(B v).map zExponent`, and
`(A v).map zBarExponent` is a permutation of `(B v).map zBarExponent`.

Remarks on the form.

- `V` stands for the complex places of a number field; the statement itself is about lists
  of characters and makes no reference to places.
- The lists `A u` and `B u` are arbitrary; their lengths are not assumed equal. The
  conclusion implies that `A v` and `B v` have the same length.
- The conclusion does not say that `A v` and `B v` agree up to order: twists see the two
  multisets, not the pairing of the `x` with the `y`. Under unlinkedness the pairing is
  recovered by `Langlands.Archimedean.ComplexUnlinkedParameterRecoveryStatement`.

## Why the statement is true

Let `C` bound the absolute values of the real parts of all `x` and `y` of the members of all
lists `A u`, `B u`; it does not depend on `N`.

1. *The divisor of one twist.* Let `d` have exponents `(x, y)` and `μ` weight `k ≥ |l_d|` and
   exponent `0`. Then `d μ` has weight `l_d + k ≥ 0` and `L(z, d × μ) = Γ_ℂ(z + x + k/2)`;
   `d^{−1} μ^{−1}` has weight `−(l_d + k)` and exponent `−t_d`, and
   `L(1 − z, d^∨ × μ^∨) = Γ_ℂ(1 − z − y + k/2)`. So the quotient for `d` has simple zeros at
   the points `−x − k/2 − n` and simple poles at the points `1 − y + k/2 + n`, `n ∈ ℕ`, and no
   others. The zeros have real part at most `C − k/2`, the poles at least `1 − C + k/2`; for
   `k > 2C` no zero meets a pole. The quotient for a list is the product over its members.
2. *Separating the places.* Take `N > 4C + 2` and characters `μ u` as in the hypothesis, of
   weights `k = k_v ≥ N` and `k_u ≥ 2k`. Every member of every list has `|l| ≤ 2C ≤ k`, so
   item 1 applies at every place. The zeros contributed by the places `u ≠ v` have real part
   at most `C − k`, the poles at least `1 − C + k`. So in the strip
   `C − k < Re s < 1 − C + k` the order of the sum is the order of the term at `v` alone:
   it counts with multiplicity the pairs `(d, n)`, `d ∈ A v`, with `s = −x_d − k/2 − n`, minus
   the pairs with `s = 1 − y_d + k/2 + n`.
3. *Reading the multisets.* Put `f_A(ξ) = #{(d, n) : d ∈ A v, n ∈ ℕ, x_d + n = ξ}`. The zeros
   of item 2 give `f_A(ξ) = f_B(ξ)` for all `ξ` with `Re ξ < k/2 − C`, and `k` is as large
   as wanted, so for all `ξ`. The multiplicity of `ξ` in the multiset of the `x_d` is
   `f_A(ξ) − f_A(ξ − 1)`, so the two multisets of `x` agree. The poles give the same for the
   `y`, with `g_A(η) = #{(d, n) : y_d − n = η}`.

The computation is that of the divisor of `Γ(1 − s − y)/Γ(s + x)`, which by the reflection
formula is the divisor of the gamma factor `γ(s, z^x z̄^y)` of Tate's thesis at a complex place.

## Provenance

Derived content, formulated for this Library. The isolation of one place by twists that move
the divisors of the other places out of a window is the archimedean counterpart of the
isolation of a finite place by highly ramified twists in Henniart–Herb, *Automorphic induction
for `GL(n)` (over local non-archimedean fields)*, Duke Math. J. 78 (1995), Lemma 8.13 and
§§8.14–8.16 (printed pp. 179–183). The local factors are those of Tate's thesis and of
Jacquet's archimedean theory for `GL_1(ℂ)`, as defined in the Library.

## Use

A premise of
`Langlands.Automorphic.Unramified.RestrictedCyclicBaseChangeComplexPlaceCompatibilityReductionStatement`,
where `V` is the set of complex places of a CM field, `A u` the parameter of a cuspidal
representation at `u` repeated `[E : F]` times, `B u` the concatenation of the parameters of
an isobaric weak base change at the places above `u`, and the characters `μ u` the
components at infinity of the Hecke characters given by `cmUnramifiedInfinityRealization`.
