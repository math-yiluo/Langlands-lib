# Centers of segments

A segment `Γ = [ρ, ν^(ℓ-1) ρ]` of length `ℓ` has center `e` when the cuspidal class
`ν^((ℓ-1)/2 - e) ρ` has scalar-uniformizer norm `1`, that is, when `Γ` is the twist by `ν^e`
of a segment that is symmetric about a unitary class. The module defines this predicate as
`SegmentCenter.HasCenter Γ e` and proves:

- `HasCenter.twist`: twisting by `ν^x` adds `x` to the center; `HasCenter.unique`: the
  center is unique;
- `hasCenter_of_isSegmentHead`: if the special head of `Γ` is unitarizable after the twist
  by `ν^(-u)`, then `Γ` has center `u`;
- `HasCenter.precedes`: if `Γ₁` precedes `Γ₂`, with centers `e₁`, `e₂` and lengths `ℓ₁`,
  `ℓ₂`, then `e₁ + 1 ≤ e₂` and `e₂ - e₁ - (ℓ₂ - ℓ₁)/2` is a natural number;
  `HasCenter.not_precedes_of_lt` is the contrapositive used for products.

The proofs compare scalar-uniformizer norms: precedence makes the base of `Γ₂` a positive
integral twist `ν^j` of the base of `Γ₁` with the support of `Γ₁ ∪ Γ₂` a segment
(`Segment.support_subset_of_base_shift`), and `x ↦ N(ν^x ρ)` is strictly decreasing, hence
injective (`strictAnti_scalarUniformizerNorm_twist`). The notion of center is the one used for Speh
representations `u(δ, k)` in Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
ÉNS 22 (1989), §I.5, and Tadić, Ann. Sci. ÉNS 19 (1986).
