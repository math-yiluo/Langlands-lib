# Descent of associated cocharacters, given the adjoint expansion

The module `Langlands.Endoscopy.Weighted.AdjointExpansionReduction` states one proposition,
`AdjointExpansionReductionStatement`, and proves nothing:

```
AdjointUnipotentExpansionStatement → FixedNegativeCentralizerCocharacterReductionStatement
```

with the propositions of the modules `Langlands.Endoscopy.Weighted.AdjointUnipotentExpansion` and
`Langlands.Endoscopy.Weighted.FixedNegativeCentralizerCocharacterReduction`, at the same universe
level. Unfolding the second, the statement reads

```
AdjointUnipotentExpansionStatement → AssociatedCocharacterDataStatement →
  AmbientBracketSurjectivityStatement → FixedNegativeCentralizerCocharacterStatement
```

## Meaning

`AdjointUnipotentExpansionStatement` describes, to first order along the weight filtration, the
adjoint action of the rational points of a dynamic unipotent subgroup `U_H(χ)`: such a point acts
trivially on each graded piece, and every Lie algebra vector of weight `j ≥ 1` is the leading term
of a rational point (Conrad, Gabber and Prasad, *Pseudo-reductive groups*, Propositions 2.1.8,
2.1.10 and 3.3.6, Lemma 3.3.8). The statement says that this fact suffices for the descent of
associated cocharacters described in the module
`Langlands.Endoscopy.Weighted.FixedNegativeCentralizerCocharacterReduction`.

## Mathematical route

The implication holds by the following argument, which this file does not formalize. Let `k` be
the finite field of characteristic `p`, `L` a separable closure, `G₀ = C°` the connected fixed
group of the tame action of `μ_m` and `X` the nilpotent element of a grade.

1. *A `μ_m`-fixed choice.* `AssociatedCocharacterDataStatement` gives a cocharacter `φ` of `G_L`.
   For `ζ ∈ μ_m(L)` the automorphism `θ_ζ` of `G_L` scales `X_L`, so `θ_ζ ∘ φ = Int(u_ζ) ∘ φ` with
   `u_ζ ∈ U(φ)(L)`, unique because `U(φ) ∩ Z_G(φ) = 1`. The group `U(φ)(L)` has exponent a power
   of `p` and a filtration with abelian quotients, and `μ_m(L)` has order prime to `p`, so a
   fixed-point argument for coprime actions on solvable groups gives `w ∈ U(φ)(L)` with
   `φ₀ = Int(w) ∘ φ` fixed by every `θ_ζ`. Such a `φ₀` factors through `G₀,L`.
2. *Descent to `k`.* Within `G₀`, the family `P_{G₀}(φ₀)(L) · φ₀` is stable under its parabolic
   subgroups and, by the fourth property of `IsAssociatedCocharacterData` and the uniqueness in
   step 1, under `Gal(L/k)`. It has at most one member in each maximal torus, by the limit
   retraction `P(φ₀) → Z(φ₀)`. The Library's `exists_cocharacter_baseChange_mem_of_optimal_properties`
   then gives a member `φ₁` defined over `k`.
3. *Homogeneity.* `X` lies in `𝔤(≥ 2; φ₁)`. Its weight-`2` component `X₂` lies in the same grade and
   has no negative centralizer for `φ₁`. `AmbientBracketSurjectivityStatement`, projected to the
   grade (`grade_bracket_lift`), gives for `i ≥ 1` a vector `z ∈ Lie(G₀)(i; φ₁)` with `⁅z, X₂⁆`
   equal to any prescribed vector of weight `i + 2` in the grade. Suppose `Y = Ad(v) X₂` with
   `v ∈ U_{G₀}(φ₁)(k)` satisfies `Y ≡ X` modulo `𝔤(≥ n; φ₁)` for some `n ≥ 3`. Take `z` of weight
   `j = n - 2` with `⁅z, X₂⁆` the weight-`n` component of `X - Y`. The second part of
   `AdjointUnipotentExpansionStatement`, for `H = G₀` and `ι` the inclusion into `G`, gives
   `u ∈ U_{G₀}(φ₁)(k)` with `Ad(u) Y ≡ Y + ⁅z, X₂⁆ ≡ X` modulo `𝔤(≥ n + 1; φ₁)`. Since the weights
   of `Lie(G)` are bounded, finitely many steps give `v ∈ U_{G₀}(φ₁)(k)` with `Ad(v) X₂ = X`, and
   `χ = Int(v) ∘ φ₁` is the required cocharacter.

The adjoint expansion enters only in step 3; steps 1 and 2 use the Library's results on dynamic
subgroups, finite-order diagonalizable actions and optimal descent.
