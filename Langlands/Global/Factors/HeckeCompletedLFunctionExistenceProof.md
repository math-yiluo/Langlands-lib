# Proof of the existence of completed Hecke L-functions

The module `Langlands.Global.Factors.HeckeCompletedLFunctionExistenceProof` proves
`Langlands.Global.HeckeCompletedLFunctionExistenceStatement` as the theorem
`Langlands.Global.heckeCompletedLFunctionExistence_proof`: every Hecke character `χ` of a number
field `K` has a completed L-function `Λ` in the sense of `HeckeCharacter.IsCompletedLFunction`.

## The proof

The theorem applies `HeckeCharacter.exists_isCompletedLFunction` to the given character. Its completed L-function is the function `Λ` of Hecke's global functional equation, which the
Library proves as `heckeGlobalFunctionalEquation_proof` (the statement
`HeckeGlobalFunctionalEquationStatement`, in the form of Tate's *Number theoretic background*,
1979, Theorem 3.5.3).

1. Take for `ψ` the standard additive character `standardGlobalAdditiveCharacter K` of the
   adeles. It is nontrivial (otherwise it would equal the trivial character, contradicting its
   field `nontrivial`) and trivial on the diagonal image of `K`
   (`standardGlobalAdditiveCharacter_diagonal`).
2. The first part of the functional equation statement provides, at every finite place `v`, a
   local component `ψ_v` of `ψ` with a self-dual Haar measure; `choose` selects them.
3. `nonempty_heckeArchData` provides archimedean data: the components of `ψ` at the infinite
   places and presentations `dR`, `dC` of the archimedean components of `χ` and `dR'`, `dC'` of
   those of `χ⁻¹`.
4. The second part of the functional equation statement, applied to these data, gives a real
   number `σ` and a function `Λ` that is meromorphic on `ℂ` and such that, for `Re s > σ`, the
   product over the finite places of the local factors of `χ` at `s` converges to `Λ s` times the
   product of the denominators of the archimedean local factors given by `dR`, `dC`.

These are exactly the clauses of `HeckeCharacter.IsCompletedLFunction χ Λ`, with `σ₀ = σ` and
the presentations `dR`, `dC`; the remaining conclusions of the functional equation (the dual
function, the epsilon factors and the functional equation itself) are not used.
