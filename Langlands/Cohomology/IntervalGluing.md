# Gluing primitives for complexes of flasque module sheaves

For a cochain complex `K` of module sheaves on a topological space `T`, `dsec K n W` is the
differential on sections over the open set `W` and `rsec K n h` is restriction to a smaller
open set. `dsec_rsec` (naturality), `dsec_dsec` (`d ∘ d = 0`) and `rsec_rsec` (composition of
restrictions) record the basic identities.

- `exists_glue₂` and `eq_of_rsec_eq₂` are the gluing and separation axioms for two open sets,
  from Mathlib's `TopCat.Sheaf.existsUnique_gluing'` and `TopCat.Sheaf.eq_of_locally_eq₂`.
- `exists_dsec_eq_of_glue`: if a cocycle `z` over `A ⊔ B` has primitives `α` over `A` and `β`
  over `B` with equal restrictions to `A ⊓ B`, the glued section is a primitive of `z` over
  `A ⊔ B`, because its coboundary agrees with `z` on both pieces.
- `exists_correction`: if the degree-`n` term is flasque (`TopCat.Sheaf.IsFlasque`) and
  `C ≤ A`, a section `α` of degree `n + 1` over `A` can be replaced by `α - dγ'` for a
  section `γ'` over `A` extending a given section `γ` over `C`. The coboundary is unchanged
  and the restriction to `C` becomes `α|_C - dγ`.
