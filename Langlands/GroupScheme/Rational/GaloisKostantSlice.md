# Galois stability of the Kostant slice of a Galois-compatible pinning

Module `Langlands.GroupScheme.Rational.GaloisKostantSlice` states
`Langlands.GroupScheme.GaloisKostantSliceStatement`. The file states the theorem and does not
prove it.

## Statement

Let `k` and `K` be fields with an algebra map `k → K` (same universe `u`), `G` an affine group
scheme over `k`, and `D : GaloisCompatiblePinningData k K G` a Galois-compatible pinning of
`G_K` (structure of the module `Langlands.GroupScheme.Rational.QuasiSplitCompatiblePinning`).
Assume `K` has good characteristic for the base of the pinning
(`Ngo.GoodCharacteristic K D.pinning.base`: characteristic zero, or larger than twice the
Coxeter bound). Then for every `σ ∈ Aut(K/k)` and every `Y ∈ Lie(G_K)(K)`:

if `Y` lies in the Kostant slice of the pinning `D.pinning`
(`Ngo.InKostantSlice D.pinning Y`, i.e. `Y - f ∈ z(e)`, where `e = Σ_a X_a` is the sum of the
simple pinning vectors, `f` the lowering vector of the principal triple through `e`, and
`z(e)` the centralizer of `e`), then so does `σ(Y)`, where `σ` acts on `Lie(G_K)(K)` through
the `k`-structure of `G` (`Lie.baseChangeGaloisEquiv k K G σ`).

## Mathematical origin

R. E. Kottwitz, *Transfer factors for Lie algebras*, Represent. Theory 3 (1999), 127–138,
§4.3 (p. 134): for a quasi-split group with a `k₀`-splitting `(B₀, T, {X_α})`, the element
`X₊ = Σ X_α` and Kostant's section through it are defined over `k₀`. The statement is the
Lie-algebra form of this rationality: the slice is mapped into itself by every element of
`Aut(K/k)`.

The reason is the following. The action of `σ` is `σ`-semilinear and preserves the bracket.
It fixes `e`, because it permutes the simple pinning vectors. It fixes the tangent vector `h`
of the sum of the positive coroots, because the torus is defined over `k` and `σ` permutes
the simple roots, hence the positive coroots. It preserves the height grading, so `(σ(h), σ(f))`
is again a principal triple through `e`; in good characteristic that triple is unique (the
proved `Ngo.principalTriple`), so `σ(f) = f`. Hence `σ` preserves `z(e)` and maps `f + z(e)`
into itself.

## Formalization choices

- The hypothesis is `Ngo.GoodCharacteristic`, the condition under which the Library defines
  the Kostant slice through the unique lowering vector `Ngo.principalMinus`; in
  characteristic zero it holds automatically.
- The module declares a local instance that the base change of `G` to `K` is affine, needed to
  form `D.pinning`; it is the same instance as in the module of
  `GaloisCompatiblePinningData`.
- No finiteness or Galois condition on `K/k` is assumed.
