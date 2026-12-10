# Proof of the restricted archimedean normalized cocycle

## Result

`restrictedCocycle : RestrictedCocycleStatement` proves the cocycle relation of
Mœglin–Waldspurger (1989), §I.1 (1), for families of archimedean normalized intertwining
operators restricted along a continuous parameter map `θ₀ : ℂ^κ → ℂ^r`, over `ℝ` and over `ℂ`.
For irreducible admissible blocks `π` and restricted presentations `Q₁` of
`t ↦ N(σ, π, θ₀(t))`, `Q₂` of `t ↦ N(σ', σπ, σθ₀(t))` and `Q₃` of `t ↦ N(σ'σ, π, θ₀(t))`, the
cleared identity

```
Q₃.den t • (Q₂.num t ∘ Q₁.num t) = (Q₁.den t * Q₂.den t) • Q₃.num t
```

holds at every `t ∈ ℂ^κ`, including the points where a denominator vanishes. The statement is
in the module `Archimedean/RestrictedCocycle`.

## Proof

The proof is one application. The module `Archimedean/RestrictedCocycleReduction` proves
`restrictedCocycle_of_normalizedCocycle : NormalizedCocycleStatement → RestrictedCocycleStatement`,
and the module `Archimedean/NormalizedCocycleProof` proves
`normalizedCocycle : NormalizedCocycleStatement`, the full cocycle for unrestricted normalized
presentations over both fields.

The reduction works as follows. The pulled-back denominators of the three full presentations
are nonzero on dense open subsets of `ℂ^κ`. On their intersection each restricted numerator is
the corresponding full value times its restricted denominator, so the full cocycle gives the
cleared restricted identity there. The induced modules are compared in their compact pictures,
which do not depend on the parameter. Each compact evaluation of the two cleared expressions is
continuous in `t`, so it agrees everywhere. Compact restriction is injective, which gives the
identity on the induced modules at every `t`.

## Source

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. École Norm.
Sup. (4) 22 (1989), 605–674: §I.1 (1), printed p. 607, for the cocycle relation, and §I.8,
printed p. 633, and §I.11, printed pp. 640–641, for families along a parameter map.
[Numdam edition](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0/)
