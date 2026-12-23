# A cofinal tower of levels over a local field

Over a local field `F` of characteristic `0` with separable closure `K`, the category `𝓘₀` of
levels `(E/F, n)` has a cofinal increasing sequence (`LevelTower F K`). Kaletha fixes such a
tower in the proof of Theorem 3.1 (T. Kaletha, *Rigid inner forms of real and p-adic groups*,
Ann. of Math. 184 (2016), printed p. 571; source id `kaletha-rigid-inner-forms-2016`):
finite Galois extensions `F = E_0 ⊂ E_1 ⊂ ⋯` with union `F̄` and a cofinal sequence `n_k`.
Here the tower comes from an enumeration of the open normal subgroups of `Γ = Gal(K/F)`,
which are countable.

## Towers from countability

- `infSeq N`: the open normal subgroups `N₀ ∩ ⋯ ∩ N_m`. They decrease (`infSeq_succ_le`) and
  `infSeq N m ≤ N k` for `k ≤ m` (`infSeq_le`).
- `countable_openNormalSubgroup_of_finite`: a finite group has finitely many open normal
  subgroups.
- `LevelTower.ofSeq N hN`: for a surjection `N : ℕ → OpenNormalSubgroup Γ`, the levels
  `(N₀ ∩ ⋯ ∩ N_m, (m + 1)!)`. A level `(N_k, n)` lies below the `max k n`-th one.
- `nonempty_levelTower_of_countable`: if `Γ` has countably many open normal subgroups (there
  is at least one, `Γ` itself), a tower exists.

## Countability over local fields

- `fixingSubgroup_fixedField_openSubgroup`, `finiteDimensional_fixedField_openSubgroup`: by
  infinite Galois theory (Mathlib's `InfiniteGalois`), an open subgroup of `Γ` is the fixing
  subgroup of its fixed field, which is finite over `F`.
- `countable_openNormalSubgroup_of_nonarchimedean`: for `F` a nonarchimedean local field of
  characteristic `0`, `Γ` has countably many open normal subgroups. The finite intermediate
  fields of `AlgebraicClosure F` are countable: for each `d` there are finitely many of degree
  at most `d`, by `Langlands.LocalField.finiteSubextensionsBoundedDegree`.
  An open normal subgroup is determined by its fixed field, transported to
  `AlgebraicClosure F` by an isomorphism `K ≃ₐ[F] AlgebraicClosure F` (`K` is an algebraic
  closure since `F` is perfect).
- `finite_gal_of_archimedean`: if `F ≃+* ℝ` or `F ≃+* ℂ`, then `Γ` is finite. For `ℝ`, the
  algebraic closure has degree `2` (`FieldTheory.finrank_algebraicClosure_of_equiv_real`).
  For `ℂ`, `F` is algebraically closed, so `K = F` and `Γ` is trivial.
- `nonempty_levelTower`: if `IsLocalInvariant F K inv`, then `𝓘₀` has a cofinal tower, by the
  two cases above.
