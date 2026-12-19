# Galois-compatible pinnings of quasi-split groups over an algebraic closure

Module `Langlands.GroupScheme.Rational.QuasiSplitClosurePinning` states
`Langlands.GroupScheme.QuasiSplitClosurePinningStatement`. The file states the theorem and does
not prove it.

## Statement

Let `k` be a field of characteristic zero, `K` an algebraic closure of `k` (`IsAlgClosure k K`,
both in the same universe `u`), and `G` an affine group scheme over `k` (`IsAffineHom G.X.hom`).
If `G` is quasi-split (`IsQuasiSplit G`), then `GaloisCompatiblePinningData k K G` is nonempty:
there are

- a split pinning of the base change `G_K`;
- a torus `T` over `k` with an inclusion `T → G` whose base change to `K` is the pinning torus
  and its inclusion;
- an action of `Aut(K/k)` by permutations on the simple roots of the pinning, which carries
  each simple root to its transport by the coefficient action of `σ` on the characters of
  `T_K`;
- compatibility of the pinning vectors: the semilinear action of `σ` on `Lie(G_K)(K)`
  coming from the `k`-structure of `G` (`Lie.baseChangeGaloisEquiv`) carries the pinning
  vector of each simple root `a` to the pinning vector of the permuted root;
- normalized simple-root maps compatible with the same action.

All of these fields are those of the structure `GaloisCompatiblePinningData` of the module
`Langlands.GroupScheme.Rational.QuasiSplitCompatiblePinning`.

## Mathematical origin

This is the existence of an `F`-splitting of a quasi-split group: a pinning
`(B, T, {X_α})` over the algebraic closure, with `B` and `T` defined over the ground field,
that is stable under the Galois group. R. E. Kottwitz, *Transfer factors for Lie algebras*,
Represent. Theory 3 (1999), 127–138, §4.3 (p. 134) fixes such a `k₀`-splitting
`(B₀, T, {X_α})` of a quasi-split group over a field `k₀` of characteristic zero with algebraic
closure `k`. In characteristic zero `K/k` is Galois, so `Aut(K/k)` is the Galois group.

The Library theorem `IsQuasiSplit.exists_galoisCompatiblePinningData` (same module as the
structure) gives such data over some finite Galois extension of `k`. The present statement asks
for it over an algebraic closure, where every `σ ∈ Aut(K/k)` acts; this is the form used when
working with the adjoint orbits of `Lie(G)(K)`.

## Formalization choices

- The conclusion is the existing structure `GaloisCompatiblePinningData k K G`, so its
  normalized root-map compatibility is part of the claim, although the Kostant-slice argument
  only uses the torus descent, the root action and the pinning-vector compatibility.
- Characteristic zero and `IsAlgClosure k K` are assumed to match Kottwitz's setting; no
  finiteness of `K` over `k` is assumed.
