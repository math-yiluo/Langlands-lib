# Commutator weights in the ambient real algebra

For an endomorphism `D` of a real vector space, `weights D s` sums its eigenspaces
with eigenvalues in `s`. `isCompl_weights` uses independence of distinct
eigenspaces to split a space spanned by eigenspaces along a partition of the
weights. `map_weights_restrict_le` compares weights on an invariant subspace
with the corresponding ambient weights.

For `D = commutator X`, the left and right multiplication identities for the
positive trace form make `D` symmetric when `σ X = X`. The spectral theorem in
`commutator_eigenspaces_span` applies to `D` and to its restriction to an
invariant subspace. The zero eigenspace is the commutant of `X`. The derivation
identity for `D` makes the product of two eigenvectors have the sum of their
weights. Induction over the sums of subspaces extends the multiplication law to
`weights_mul`.

The strictly negative weights are closed under products. In
`exp_sub_one_mem_negative`, each positive degree term of the exponential series
lies in that closed subspace. The nonnegative weights form a subalgebra and the
zero-weight projection is multiplicative there. In `zeroWeightHom`, a product
with at least one strictly positive weight and the other nonnegative has
strictly positive weight, so only the product of the two zero-weight parts
survives projection. Continuity of this algebra homomorphism gives the
exponential identity in `exp_nonnegative_and_project`.

## Origin

The negative and nonnegative splitting corresponds to the two signs used for
the open cell of a diagonal cocharacter in Example 2.1.1 and Proposition 2.1.2
of Conrad–Gabber–Prasad, *Pseudo-reductive groups*, second edition, printed
pp. 45–48. Here the weight spaces come directly from the real commutator
operator. The trace form applies the symmetric linear realization of
Wallach, *Real Reductive Groups I*, §2.1.1, printed p. 42, as expressed in the
Library by `involutionTraceForm` and `traceInnerProductCore`.

- `conrad-gabber-prasad-2015-pseudo-reductive`, SHA-256 `1b77af44c90211db9a3efa50896a3722f4fd2df332b7ce2ec52202eb243e7f54`.
- `wallach-1988-real-reductive-groups-i`, SHA-256 `c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.
