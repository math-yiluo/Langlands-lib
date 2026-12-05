# Connected affine charts of constant relative dimension

- `isAffineOpen_of_isClopen`: a clopen subset of an affine scheme `X` is an
  affine open. Its preimage in `Spec Γ(X)` is clopen, hence the basic open set
  of an idempotent global section `e`, and the subset is `X.basicOpen e`.
- `exists_connected_affine_chart`: let `f : Y ⟶ Z` be smooth with `Y` locally
  Noetherian. Every point `y` has an affine open neighborhood `U` that is
  connected and on which `f` is smooth of some constant relative dimension `d`.
  Take an affine open around `y`, then the connected component of `y` in it,
  which is open (the scheme is locally Noetherian) and clopen, hence affine by
  the first lemma; the relative dimension is constant on a connected smooth
  scheme by `smoothConnectedRelativeDimension`.

Both are standard: the open and closed subsets of `Spec R` are the loci of
idempotents of `R` (Mathlib's `PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen`),
and a smooth morphism has locally constant relative dimension.
