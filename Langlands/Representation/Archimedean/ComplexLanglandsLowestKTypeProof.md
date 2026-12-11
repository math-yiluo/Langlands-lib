# Proof that the lowest `U(n)`-type survives in the Langlands quotient

Module: `Langlands.Representation.Archimedean.ComplexLanglandsLowestKTypeProof`.

The theorem `Langlands.Archimedean.complexLanglandsLowestKType` proves
`Langlands.Archimedean.ComplexLanglandsLowestKTypeStatement` (module
`ComplexLanglandsLowestKTypeStatement`), at its universe parameter `u`. It uses the axioms
`propext`, `Classical.choice` and `Quot.sound`.

## Statement

Let `(ρ, π)` be an irreducible `(𝔤𝔩_n(ℂ), U(n))`-module on `V`, and let
`d : Fin n → ComplexCharacterData` be characters in the Langlands order. Let `A` be a nonzero
intertwining map from the `U(n)`-finite functions `X(List.ofFn d)` of the standard module to
`V`. Let `τ` be a permutation with `p ↦ l_{τ p}` decreasing, where `l_k = (d k).weight`. Then
`V` contains a highest weight vector of weight `p ↦ l_{τ p}` for `complexCompactAction π`.

## Proof

The helper modules are `LowestKTypeHolomorphic`, `LowestKTypeVector`, `LowestKTypePerm`,
`LowestKTypeTransport`, `LowestKTypeIwasawa`, `LowestKTypeChart`, `LowestKTypeFrobenius`,
`LowestKTypeSwap`, `LowestKTypeChain` and `LowestKTypeWeights`, in namespace
`Langlands.Archimedean.LowestKType`.

1. *Order.* The Langlands order (`IsComplexLanglandsOrdered`, a pairwise condition on
   `List.ofFn d`) gives `Re t_q ≤ Re t_p` for all `p ≤ q` (`List.pairwise_ofFn`).
2. *Sorting.* Let `σ₀ = Tuple.sort l`, so that `l ∘ σ₀` is non-decreasing. By
   `exists_minorWeight`, `l ∘ σ₀ = minorWeight c e` for some `c`, `e`.
3. *Lowest vector.* `exists_lowestVector` gives `f₀ ∈ X(List.ofFn d)` with
   `f₀(κ) = M(P_{σ₀} κ)` on `U(n)`. It is a highest weight vector of weight
   `p ↦ rightWt c e p` for `complexCompactAction` of the standard module.
4. *Long intertwiner.* `reach_revPerm` (for `π = 1`) gives an intertwining map
   `T : X(List.ofFn d) → X(List.ofFn (d ∘ rev))` with `T f₀ ≠ 0`. Since
   `List.ofFn (d ∘ rev) = (List.ofFn d).reverse` (`ofFn_comp_revPerm`), `T` is an intertwining
   map to the standard module of the reversed list.
5. *Kernel.* `ker A` is a `(𝔤, K)`-submodule (`isGKSubmodule_ker_of_intertwine`), and it is
   proper because `A ≠ 0`. The Library's `complexReverseIntertwinerKernelReduction`, applied to
   `complexTemperedStandardIrreducible`, proves `ComplexReverseIntertwinerKernelStatement`:
   every intertwiner to the reversed standard module vanishes on every proper
   `(𝔤, K)`-submodule. So `ker A ≤ ker T`, and `A f₀ ≠ 0` because `T f₀ ≠ 0`.
6. *Weight.* `rightWt c e p = minorWeight c e (rev p) = l_{σ₀(rev p)}`
   (`rightWt_eq_minorWeight_rev`). The map `p ↦ l_{σ₀(rev p)}` is decreasing, so
   `l ∘ σ₀ ∘ rev = l ∘ τ` (`Tuple.unique_antitone`).
7. *Conclusion.* `A` commutes with `complexCompactAction`, since it commutes with the Lie
   algebra action. So `A f₀` is a nonzero highest weight vector of weight `p ↦ l_{τ p}`.

## Sources

* D. A. Vogan, Jr., *The unitary dual of GL(n) over an archimedean field*, Invent. Math. 83
  (1986), 449–505:
  * (5.2)–(5.4), p. 459: `U(n)`-types and their highest weights;
  * Theorem 4.9, p. 459: uniqueness and multiplicity one of the lowest `K`-type;
  * Theorem 6.4(a), p. 464: an irreducible `(𝔤, K)`-module and its standard module have the
    same lowest `K`-types.
* A. W. Knapp and D. A. Vogan, Jr., *Cohomological Induction and Unitary Representations*,
  Princeton University Press, 1995, Theorem 11.198, p. 741 (the Langlands classification).

The implemented proof follows a different route from these sources. It is explicit for
`GL_n(ℂ)`:
* a minor-monomial lowest vector;
* rank-one Jacquet functionals;
* multiplicity one;
* the Library's kernel property of the intertwiner to the reversed standard module.
