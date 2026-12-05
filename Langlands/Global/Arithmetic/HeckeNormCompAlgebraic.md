# Algebraicity of the composite of a Hecke character with the norm

Module `Langlands.Global.Arithmetic.HeckeNormCompAlgebraic`, namespace
`Langlands.Global.Harris`.

## Contents

Let `A` be a totally complex number field, `C` a totally complex finite extension of `A`, and
`χ` a Hecke character of `A`. `HeckeCharacter.normComp (L := C) χ` is the Hecke character
`χ ∘ N_{C/A}` of `C`.

* `isAlgebraicAfterTwist_normComp`: if `χ` is algebraic after the twist by `‖·‖^{b/2}`
  (`IsAlgebraicAfterTwist b χ`, module `Langlands.Global.Arithmetic.HarrisDatumArchimedean`),
  then so is `χ ∘ N_{C/A}`. Its infinity type at a complex embedding `σ` of `C` is the
  infinity type of `χ` at `σ|_A`.
* `isAlgebraic_normComp`: if `χ` is algebraic (`IsAlgebraic`), so is `χ ∘ N_{C/A}` (the case
  `b = 0`, by `isAlgebraicAfterTwist_zero_iff`).

The private lemmas of the module concern the map of completions `K_v → L_w` induced by a field
embedding `f : K → L` with `w|_K = v` (`completedMap`): its continuity, functoriality,
agreement with the completion map of an algebra, and surjectivity when `K` is totally complex
(both completions are `ℂ`). They also show that the complex embedding of `w` restricts to the
complex embedding of `v` or to its conjugate.

## Proof

The archimedean component of `ψ = χ ∘ N_{C/A}` is a product over the complex places `w` of
`C`, so it suffices to check the defining identity of algebraicity place by place:

`ψ_w(y) · ‖y‖^b = y^{s(σ_w)} · ȳ^{s(σ̄_w)}`, with `s(σ) = t(σ|_A)`,

where `t` is the infinity type of `χ`. Let `v = w|_A`. Since `A` is totally complex, `w` is
unramified over `v` and `A_v → C_w` is an isomorphism `ℂ → ℂ`. So every `y ∈ C_w^×` is the image
of some `x ∈ A_v^×`, and the local norm of the image of `x` is `x` itself (local degree one).
Hence `ψ_w(y) = χ_v(x)` (`ideleClassNorm_ofCompletion`). The identity for `χ` at `v`, applied to
the idele concentrated at `v`, gives the identity for `ψ` at `w`. There are two cases: the
embedding of `w` restricts to that of `v`, or to its conjugate; in the second case the two
exponents are exchanged together with `y` and `ȳ`.

The development is written for `χ ∘ N_{C/A}` transported along a ring isomorphism `T ≃ A`
(`HeckeCharacter.comap`); the theorems above are the case of the identity of `A`.

## Origin

This is the standard fact that composing an algebraic Hecke character with the norm gives
an algebraic Hecke character whose infinity type is the restriction of that of `χ`. It is
needed for the Hecke character `μ` in `RightFrame.IsClozelSimilitudeTransfer`, which is built
from a Hecke character of the imaginary quadratic field through the norm. The proof here is
a direct computation at the archimedean places, derived for this Library.
