# An additive character of conductor `ϖ O`

Henniart–Herb, *Automorphic induction for GL(n)*, Appendix A.1 (printed
p. 185), use an additive character of the local field trivial on the maximal
ideal of its ring of integers and nontrivial on the ring itself. This module
shows that such a character exists, with values in the unit circle, for every
nonarchimedean local field `K` with ring of integers `O = 𝒪[K]`. The proof is
internal.

## Statements

* `addCharToCircle ψ`: a complex additive character `ψ` of a finite additive
  group takes values of norm one (Mathlib's `AddChar.norm_apply`), so it is a
  character with values in `Circle`; `coe_addCharToCircle` gives its values.
* `exists_addChar_trivial_maximalIdeal`: there is `ψ : AddChar K Circle`
  with `ψ(t) = 1` for every `t` in the maximal ideal of `O`, viewed in `K`
  (`maximalIdealInField 𝒪[K] K`), and `ψ(c) ≠ 1` for some `c ∈ O`.

## Proof

The residue field `𝓀[K]` is finite, so it has a complex additive character
`ψ₀` with `ψ₀(1) ≠ 1` (Mathlib's `AddChar.exists_apply_ne_zero`). Composing
the corresponding circle-valued character with the residue map gives a
character of `O` that is trivial on the maximal ideal and takes the value
`ψ₀(1) ≠ 1` at any lift of `1`. The inclusion `O → K` is injective, and the
circle group is divisible, so the Library theorem
`Plancherel.exists_circle_character_extension` extends this character to `K`.
