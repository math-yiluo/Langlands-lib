# Proof of the restriction to the characters in the Proposition 4.8 descent

Module `Langlands.Global.Arithmetic.HarrisProposition48DescentRestrictionCharactersProof`. It
proves `Langlands.Global.Harris.Proposition48DescentRestrictionCharactersStatement` (module
`HarrisProposition48DescentMultiplicityReduction`), the first part of Henniart (2001), §5.10:
the restriction of the `ℓ`-adic representation attached to the finite-order twist
`T₀ = S₀ ⊗ (ψ ∘ det)` to the `a` characters `η^{i_k}`.

## The theorem

`proposition48DescentRestrictionCharacters : Proposition48DescentRestrictionCharactersStatement.{uF, uV}`.
It uses only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## The proof

The proof introduces the data and hypotheses of the statement and applies
`proposition48DescentRestrictionCharacters_of_isAlgebraic` (module
`HarrisProposition48DescentRestrictionCharactersCore`), which proves the conclusion under the
hypothesis that `ψ` is algebraic and omits the hypotheses it does not use: that `Q` is spaced,
the instance `IsCMField D`, `1 ≤ r`, the unitary central character, conjugate self-duality
and Galois stability of `S`, and conjugate self-duality and regular highest weight of `T₀`.

- The field `E = Q.E` of the problem is a CM field, hence totally complex, and `ψ` has finite
  order by hypothesis. So `ψ` is algebraic (`isAlgebraic_of_hasFiniteOrder`, module
  `Langlands.Galois.HeckeCharacterCoefficientRealization`): if `ψ ^ m = 1`, every
  archimedean idele of the totally complex field `E` is an `m`-th power, so the archimedean
  component of `ψ` is trivial and `ψ` is algebraic with infinity type `0`.
- The statement's `letI` for the compact space `AdeleQuotient D` is the instance
  `compactSpace_adeleQuotient D`, which the proof supplies to the core theorem.

The core theorem carries the argument of Henniart (2001), §5.10: realize `ψ`, `η` and
`ξ · ‖·‖^{b/2}` as `ℓ`-adic characters, form `B = ρ_ψ ⊗ Ind ρ_ξ`, compare the restriction of
`R` to `Gal(D̄/D)` with `a` copies of the restriction of `B` by Chebotarev density and
Brauer–Nesbitt, use that `R` is semisimple and Clifford theory for the cyclic quotient
`Gal(D/E)` to write every characteristic polynomial of `R` as the product of those of twists of
`B` by powers `ρ_η^{i_k}`, and read off Euler polynomials at almost every place. Its page explains each step.

## Sources

- G. Henniart, *Sur la conjecture de Langlands locale pour `GL_n`*, J. Théor. Nombres
  Bordeaux 13 (2001), §5.10, printed p. 181 (first part, up to the decomposition
  `Σ_T = (twist) ⊗ Σ_j ⊗ (χ_1 ⊕ … ⊕ χ_a)`). Registered
  `henniart-2001-langlands-locale-gln-jtnb`, SHA256
  `c9db009ee2f2e561d834b9e1ef07a8b27ff40d0edd19546d3351f38f39b2dac5`.
- M. Harris, *The local Langlands conjecture for `GL(n)` over a `p`-adic field, `n < p`*,
  Invent. Math. 134 (1998), Lemma 1.6 and its proof (printed pp. 188–189), the source of the
  finite-order twist `ψ`. Registered `harris-1998-local-langlands`, SHA256
  `7934239ea37d0b91f741ae70c2ac157fe5d619cda4dd992ac24e39ae460c375b`.
