# The completed L-function of a Hecke character

The module `Langlands.Global.Factors.HeckeCompletedLFunction` defines the predicate
`Langlands.Global.HeckeCharacter.IsCompletedLFunction χ Λ`. It says that a function
`Λ : ℂ → ℂ` is the completed L-function

`Λ(s) = L(χ, s) = ∏_v L(χ_v ω_s)`,   `ω_s = ‖·‖^s`,

of a Hecke character `χ : HeckeCharacter K` of a number field `K`, the product running over all
places, finite and archimedean (Tate (1979), (3.5.1)). The module contains only this definition.

## The definition

`χ.IsCompletedLFunction Λ` is the conjunction of

1. `MeromorphicOn Λ Set.univ`: `Λ` is meromorphic on `ℂ`;
2. there are a real number `σ₀`, presentations `dR v` of the components `χ.infiniteComponent v`
   at the real places (`IsRealCharacterPresentation`) and `dC v` at the complex places
   (`IsComplexCharacterPresentation`), such that for every `s` with `Re s > σ₀` the product over
   the finite places `v` of
   `LocalFactor.PadicAbelian.lFactor (CompletionPadic.topologicalData v) (χ.finiteComponent v) s`
   converges unconditionally (`HasProd`) to

   `Λ s · (∏_{v real} (dR v).lFactor.denominator s) · ∏_{v complex} (dC v).lFactor.denominator s`.

These are the objects and the normalization of clause 2 of
`Langlands.Global.HeckeGlobalFunctionalEquationStatement` in
`Langlands.Global.Factors.HeckeFunctionalEquationStatement`. Its page describes them in detail. In
brief:

- the finite local factor `PadicAbelian.lFactor (topologicalData v) η s` is `(1 - η(π) q_v^{-s})^{-1}`
  when `η` is unramified and `1` otherwise, Tate (3.1.3) for `η ω_s`;
- `(dR v).lFactor` and `(dC v).lFactor` are the archimedean factors `L(χ_v ω_s)` of Tate §3.1
  (the real factor (3.1.1) and the complex factor on p. 13), `Γ_ℝ` and `Γ_ℂ` at shifted arguments, given by entire reciprocal denominators, so
  the archimedean product of denominators is the reciprocal of `∏_{v | ∞} L(χ_v ω_s)`.

So clause 2 says that for `Re s > σ₀`, `Λ(s)` is the product of all the local factors of `χ` at
`s`.

## Remarks

- A presentation of a real or a complex character is unique: the parity, or the weight, and the
  exponent are determined by the character (see `RealCharacterData` and `ComplexCharacterData` in
  `Langlands.LocalFactor.ArchimedeanAttachment`). The existential quantifier over `dR` and `dC`
  therefore fixes the archimedean factors.
- `Λ` is determined by `χ` up to its values on a discrete closed subset of `ℂ`. Two such
  functions agree on a right half-plane wherever the archimedean denominators do not vanish, and
  the denominators are entire and not identically zero. Two functions meromorphic on `ℂ` that agree
  on a nonempty open set agree off a discrete closed set (Mathlib's `MeromorphicOn` does not
  constrain values at poles or at removable singularities). Statements that use `Λ` should
  therefore evaluate it only at points where it is analytic, or at points off a discrete set.
- Such a `Λ` exists for every Hecke character. Clauses 1 and 2 of
  `HeckeGlobalFunctionalEquationStatement`, applied to `χ` and to a nontrivial character of
  `𝔸_K` trivial on `K`, provide it. That statement is proved in
  `Langlands.Global.Factors.HeckeFunctionalEquationProof` (`heckeGlobalFunctionalEquation_proof`).

## Sources

- John Tate, *Number theoretic background*, Proc. Sympos. Pure Math. 33, Part II (1979), 3–26,
  DOI 10.1090/pspum/033.2/546607. Printed page `p` is PDF page `p + 9` of the retained volume.
  Section 3.1: (3.1.1), printed p. 12 (PDF p. 21), the real factor; the complex factor, printed
  p. 13 (PDF p. 22), where the retained edition labels it (3.2.1); and (3.1.3), printed p. 13
  (PDF p. 22), the nonarchimedean factor. Section 3.5: (3.5.1) and Theorem (3.5.3), printed p. 16
  (PDF p. 25), the complete product over all places and its convergence in a right half-plane.
  Source `tate-1979-number-theoretic-background`.
