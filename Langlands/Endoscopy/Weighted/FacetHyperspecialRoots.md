# Root lines of a split pinning

For a split pinning `p` of a reductive group over a field `k`:

- `finrank_rootSpace`: every root space has dimension one.
- `neg_root_eq`: the negative of a simple root is again a root, with the expected index.
- `corootH_ne_zero'`: when `2 ≠ 0` in `k`, the coroot vector of a simple root is nonzero.
- `linked_scale`: if `xp`, `xm` are torus-equivariant additive maps of weights `±α` satisfying
  the rank-one relation along the coroot of `α`, then for Kostant root maps `r` of `p` there
  is one scalar `s` with `d xp (1) = s • e_α` and `d (r.neg α) (1) = s • d xm (1)`. The proof
  compares the brackets `[d xp, d xm]` and `[e_α, f_α]`, both equal to the coroot vector, in
  the one-dimensional root spaces.
