# The cocycle relation for restricted families of archimedean normalized operators

## Statement

`RestrictedCocycleStatement` is the conjunction of `RestrictedCocycleFor ℝ
realParameterSystem` and `RestrictedCocycleFor ℂ complexParameterSystem`.

`RestrictedCocycleFor F S` says the following, for the archimedean data `S` of
`F` and the additive character `ψ_a` (`a ∈ Fˣ`). Let `B` be a block shape of `N`,
`π = (π_1, …, π_r)` irreducible admissible blocks of `B`, `σ, σ' ∈ S_r`, `κ` a
finite type and `θ₀ : ℂ^κ → ℂ^r` any map. Let

* `Q₁` be a presentation of `t ↦ N(σ, π, θ₀(t))`,
* `Q₂` a presentation of `t ↦ N(σ', σπ, σθ₀(t))`, and
* `Q₃` a presentation of `t ↦ N(σ'σ, π, θ₀(t))`,

each the restriction along its parameter map (`IsRestrictedPresentation`) of a
presentation of the normalized operator (`IsNormalizedPresentation S a`). The
restriction hypotheses include continuity of the parameter maps. The identity
holds for every `t ∈ ℂ^κ`.

```
Q₃.den t • (Q₂.num t ∘ Q₁.num t) = (Q₁.den t * Q₂.den t) • Q₃.num t,
```

as maps `I(π, θ₀(t)) → I(σ'σπ, σ'σθ₀(t))`. Here the block shape of `σ'σπ`
reached through `σπ` is definitionally the block shape of `(σ'σ)π`, so the two
sides have the same type.

Wherever the three denominators do not vanish this is the relation
`N(σ', σπ, σθ₀(t)) ∘ N(σ, π, θ₀(t)) = N(σ'σ, π, θ₀(t))` between the values. The
statement asks for it with denominators cleared at every `t`, including the
points where a restricted family has a pole.

## Mathematical origin

For a point `λ` where the three normalized operators are holomorphic, the
relation is MW §I.1 (1), the cocycle relation of the normalized operators, stated
in the Library for these operators as `NormalizedCocycleFor`.

`IsRestrictionOf` gives equality of the restricted and full presentations after
clearing denominators, and requires the nonvanishing locus of the pulled-back
full denominator to be dense. The three pulled-back denominators are
continuous, so these loci are open. The nonvanishing loci for `Q₁.den`,
`Q₂.den` and `Q₃.den` are dense and open because each denominator is entire
and somewhere nonzero. On the intersection of all six loci the values of the
`Q_i` are values of the full normalized operators, so §I.1 (1) gives the
relation there.

To extend the cleared identity to every `t`, identify the induced modules with
their compact pictures via `compactRestriction`. This identification is
injective by `GL_N(F) = P K`, and the compact-picture spaces are independent of
the parameter. A map of `(𝔤, K)`-modules preserves `K`-types, and
admissibility of the inducing blocks makes each `K`-isotypic subspace of
the compact picture finite-dimensional. On one such fixed subspace, a finite
set of chart evaluations determines the matrix entries of the numerators.
These entries are entire in `t` by the pointwise condition in
`MeromorphicFamily`. The cleared composition is therefore continuous on each
`K`-isotypic subspace, where equality on the dense set implies equality
everywhere. Every input is `K`-finite, so the resulting identity holds on the
whole induced module.

MW use the families along a parameter map in §I.8, p. 633, and §I.11,
pp. 640–641. There `θ₀` is the affine map `t ↦ w'⁻¹λ(t)` from `ℂ^m` to the
parameters of the blocks of the segments.

## Source

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
École Norm. Sup. (4) 22 (1989), 605–674. See §I.1 (1), printed p. 607, for the
cocycle and §I.8, printed p. 633, and §I.11, printed pp. 640–641, for the
restricted families. [Numdam edition](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0/)

The retained source is `moeglin-waldspurger-1989-residual-spectrum` with
SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
