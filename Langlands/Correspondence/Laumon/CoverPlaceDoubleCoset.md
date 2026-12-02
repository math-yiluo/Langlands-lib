# Double cosets of the decomposition group and the points of a finite cover above a point

Module `Langlands.Correspondence.Laumon.CoverPlaceDoubleCoset`, namespace
`Langlands.Henniart.Laumon`.

## Statement

`CoverPlaceDoubleCosetStatement` (universe `u` of the curves). This module states it and does
not prove it.

Hypotheses on `k`, `X`, `Y`, `f`, `hgen` and separability are those of
`InducedCompletionSwanStatement` (module `Langlands.Correspondence.Laumon.InducedCompletionSwan`):
`k` a finite field, `X` and `Y` integral, smooth of relative dimension one, separated, quasi-compact
and locally of finite type over `k`, `f : Y ⟶ X` finite with `f (η_Y) = η_X` and
`K(Y) / K(X)` separable. The statement quantifies over:

* `τ : SeparableClosure K(Y) ≃+* SeparableClosure K(X)` with `hτ`: `τ` is the identity on `K(X)`;
* a closed point `x : X.left.finitePoints` with a completion choice
  `cx : PointCompletionChoice X.left x` (module `Langlands.Correspondence.Laumon.EulerPoincare`);
* a completion choice `cy y : PointCompletionChoice Y.left y` at every closed point `y` of `Y`.

It asserts that there is `s : Y.left.finitePoints → Gal(K(X)^sep/K(X))` such that:

1. for every `g ∈ Gal(K(X)^sep/K(X))` there is exactly one closed point `y` with `f y = x` such
   that `g = ιD(d) * s y * galoisTransportHom τ hτ h` for some `d` in the decomposition group
   `Gal(K(X)^sep/placeDecompositionField X cx.W cx.Q)` (`ιD = AlgEquiv.restrictScalarsHom K(X)`)
   and some `h ∈ Gal(K(Y)^sep/K(Y))`. So `y ↦ D (s y) H` is a bijection from the points above
   `x` onto the double cosets `D \ G / H`, where `H` is embedded in `G` by
   `galoisTransportHom τ hτ : σ ↦ τ σ τ⁻¹` (module
   `Langlands.Correspondence.Laumon.GaloisTransportEmbedding`);
2. for every `y` above `x` and every `a ∈ K(Y)^sep`,
   `cx.datum.sepValuation (s y (τ a)) ≤ 1 ↔ (cy y).datum.sepValuation a ≤ 1`: the valuation of
   `K(Y)^sep` obtained from the valuation of the datum of `cx`
   (`PlaceCompletionDatum.sepValuation`, module
   `Langlands.Correspondence.Laumon.PlaceCompletionDatumComparison`) through `s y ∘ τ` has the
   valuation ring of the valuation of the datum of `cy y`.

## Mathematical content

Let `L = τ(K(Y))`, so that `H` is `Gal(K(X)^sep/L)`, and let `v` be the valuation of the datum
of `cx`, whose stabilizer is the decomposition group `D`. The valuations `v ∘ g` restricted to
`L` (for `g ∈ G`) are the extensions to `L` of the valuation of `K(X)` at `x`, and every
extension arises: the Galois group acts transitively on the places of `K(X)^sep` above a place
of `K(X)` (Serre, *Local Fields* (`serre-1979-local-fields`), I §7, Proposition 19, printed
p. 20, at each finite Galois level, and compactness of the Galois group). Two elements give the
same place of `L` exactly when they lie in the same double coset `D g H`. The places of `K(Y)`
above the place of `x` correspond to the factors of `K(Y) ⊗ K(X)_x` (II §3, Theorem 1 and
Corollary 1, printed pp. 30–31) and, `Y` being normal and finite over `X`, to the closed points
`y` of `Y` above `x`. Finally the places of `K(Y)^sep` above `y` are conjugate under `H`, so the
representative `s y` can be chosen in its double coset to make `v ∘ s y ∘ τ` equivalent to the
valuation of `cy y`; equivalent valuations have the same valuation ring.
