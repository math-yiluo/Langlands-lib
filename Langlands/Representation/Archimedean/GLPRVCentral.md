# Lowest weight vectors from a nonzero map onto `Q(ζ)`

`Langlands/Representation/Archimedean/GLPRVCentral.lean` proves `exists_lowest_of_map`. Let
`M` be a finite-dimensional module over `U(𝔤𝔩_n(ℂ))` in which generalized weight vectors are
weight vectors, and let `Ψ : M → C` be a module map with `Ψ ≠ 0`. Suppose `C` satisfies
`IsLowestCyclic ζ k g`. Then `M` contains a nonzero lowest weight vector of weight `ζ`.

## Results

- `IsLowestCyclic.center_smul`: the Gelfand central element `gel k` acts on all of `C` by the
  scalar `chiGel ζ k = Σ_a gv ζ k a`.
- `lowest_center_smul`: `gel k` acts on a lowest weight vector of weight `μ` by `chiGel μ k`.
- `eq_of_mem_maxGenEigenspace`: an eigenvector of `f` with eigenvalue `a` lying in the
  generalized eigenspace for `b` forces `a = b`.

## Proof

Let `E` be the joint generalized eigenspace of the operators `gel k` on `M` for the character
`chiGel ζ`.
1. `M` is the sum of the joint generalized eigenspaces of the commuting family `gel k`
   (`Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo`).
2. `Ψ` kills every joint generalized eigenspace whose character differs from `chiGel ζ`. Since
   `Ψ ≠ 0`, it follows that `E ≠ 0`.
3. `E` is a submodule, since the `gel k` are central. By `exists_lowest_of_ne_bot`, `E` contains
   a nonzero lowest weight vector `v` of some weight `μ`.
4. `v` has central character `chiGel μ`, and also `chiGel ζ` because `v ∈ E`. So `μ + δ` is a
   permutation of `ζ + δ` (`GelfandSeparation.exists_perm_of_gel_eq`).
5. Both weights have natural adjacent gaps; for `μ` this is `lowest_gap`. Hence
   `perm_eq_one_of_strictShift` gives `μ = ζ`.
