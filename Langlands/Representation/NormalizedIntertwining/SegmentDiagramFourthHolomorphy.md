# Holomorphy of the fourth operator of the segment diagram

The module `Langlands.Representation.NormalizedIntertwining.SegmentDiagramFourthHolomorphy`
supplies one input of the commuting diagram of normalized operators used for the Proposition
of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)* (Ann. Sci. ÉNS 22, 1989), §I.11:
holomorphy and nonvanishing of the operator `A₄` on the reordered blocks, restricted along
an affine parameter map. The argument is derived. It is arranged for the Library's restricted
rational families (`AffineRestriction`) and their cancellation of vanishing denominators
(`RestrictedCancellation`).

## Setting

Fix blocks `π` of shape `B`, irreducible and admissible, permutations `w'`, `w`, `σ` of the
blocks, and an affine parameter map `θ(t) = c + n t` on `ℂ^q` with integer matrix `n` and
complex constant term `c`. Write `λ(t) = w'θ(t)` and `wλ(t) = ww'θ(t)`. The six restricted
normalized families are those of `SegmentDiagramDescent`:

| name | operator | restricted along |
| --- | --- | --- |
| `H₁` | `N(w', π)` | `θ` |
| `H₂` | `N(w, w'π)` | `λ` |
| `H₃` | `N(ww', π)` | `θ` |
| `H₄` | `N(σw, w'π)` | `λ` |
| `H₅` | `N(σww', π)` | `θ` |
| `H₆` | `N(σ, ww'π)` | `wλ` |

Both fourth-operator lemmas assume `NormalizedCocycleStatement`. Its restriction gives the
cleared relations by `restrictedCocycle` and the corresponding identities of regular values
by `restrictedCocycle_value`. In the diagram those identities are `A₃ = A₂ ∘ A₁`,
`A₅ = A₄ ∘ A₁` and `A₄ = A₆ ∘ A₂`.

## A numerator kills the kernel of a factor

`RationalFamily.num_apply_eq_zero_of_factor` concerns rational families `L : π₀ → π₃`,
`R : π₃ → π₂` and `P : π₀ → π₂` along parameter maps on `ℂ^ι`, with cleared composition
`den_P(t) · R_num(t) ∘ L_num(t) = den_L(t) den_R(t) · P_num(t)` at every `t`. Suppose the regular
values of `L` factor as `L(t) = E(t) ∘ D(t)`, where every `D(t)` is surjective and all `D(t)`
are given by one linear map `d` on compact charts. Then `P_num(t)` vanishes on the kernel of
`D(t)` for every `t`, including the zeros of the denominators.

Proof. The points where `L` and `R` are both regular form an open dense set
(`isEntire_regularEval`, `isOpen_dense_inter`). There `L_num = den_L · L` kills the kernel of
`D`, so the cleared composition gives `P_num f = 0` for `f` in the kernel. The descent lemma
`RationalFamily.exists_factorThrough` then factors `P_num(t)` through `D(t)` at every `t`, which
gives the vanishing everywhere.

## Holomorphy of `A₄`

`segmentDiagram_fourth_isHolomorphicAt` uses the affine parameter map and the normalized
cocycle. It takes a block family `J` with parameters `μ(t)`, surjective maps
`D(t) : I(w'π, λ(t)) → I(J, μ(t))` given by one compact-chart map `d`, and injective maps
`E(t) : I(J, μ(t)) → I(ww'π, wλ(t))`. It also assumes the following.

1. every presentation `L` of `H₂` has regular values `L(t) = E(t) ∘ D(t)`;
2. `H₆` and `H₄` have presentations;
3. for an open set `U`, at every `t ∈ U` the families `H₁`, `H₂`, `H₃` and `H₅` are holomorphic,
   and the image of every value `A₂` of `H₂` lies in the image of every value `A₃` of `H₃`.
   The inclusion is stated pointwise: for every `h` there is `f` with
   `inducedEval (A₂ h) g = inducedEval (A₃ f) g` for all `g`.

The conclusion is that `H₄` is holomorphic at every `s ∈ U`.

Proof. This is `isHolomorphicAt_restricted_of_vanishing` for `H₄` along `λ`, whose
coordinates `c(w'⁻¹ i) + ∑ₖ n(w'⁻¹ i, k) tₖ` have integer linear coefficients, as do those of
the target parameter `σww'θ`. It remains to show that at every `t ∈ U` where the
denominator of a presentation `Q` of `H₄` vanishes, the numerator `Q_num(t)` is zero. Take
holomorphic presentations `R₁`, `L`, `R₃`, `R₅` of `H₁`, `H₂`, `H₃`, `H₅` at `t`, and a
presentation `R` of `H₆`.

- Apply `num_apply_eq_zero_of_factor` to `L`, `R`, `Q` to show that `Q_num(t)` kills the
  kernel of `D(t)`. The cocycle gives the cleared equality
  `den_Q(t) · (R_num(t) ∘ L_num(t)) = den_L(t) den_R(t) · Q_num(t)`. At common regular
  points the corresponding identity is `A₄ = A₆ ∘ E ∘ D = N_σ ∘ D`, where `N_σ = A₆ ∘ E`
  acts on the realization `I(J, μ(t))` of the reversal image.
- `Q_num(t)` kills the image of `A₁ = R₁(t)`: the cleared relation `A₅ = A₄ A₁` at `t` reads
  `den_{R₅}(t) · Q_num(t) ∘ R₁,num(t) = den_{R₁}(t) den_Q(t) · R₅,num(t)`, and its right side is
  zero because `den_Q(t) = 0`. Since `R₁` and `R₅` are regular at `t`, this gives
  `Q_num(t) ∘ A₁ = 0`.
- The image of `A₁` and the kernel of `D(t)` span the source: given `f`, the inclusion of
  images gives `g` with `A₃ g = A₂ f`. Since `A₃ = A₂ A₁` and `A₂ = E(t) ∘ D(t)` with `E(t)`
  injective, `D(t)(f - A₁ g) = 0`.

Writing `f = A₁ g + (f - A₁ g)` shows `Q_num(t) f = 0`.

## Nonvanishing of `A₄`

`segmentDiagram_fourth_exists_value_ne_zero` uses the normalized cocycle with any parameter
map `θ`. Suppose `H₁`, `H₄` and `H₅` are holomorphic at `s` and every value of `H₅` at `s` is
nonzero. Choose regular presentations at `s` for the three families. Their values satisfy
`A₅ = A₄ ∘ A₁` by `restrictedCocycle_value`, so `A₄ = 0` would force `A₅ = 0`. The chosen
value of `H₄` is therefore nonzero.
