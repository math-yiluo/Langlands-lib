# Rational points of Galois-stable regular toral Lie orbits

Module `Langlands.Endoscopy.Weighted.QuasiSplitRegularLieOrbit` states
`Langlands.Endoscopy.Weighted.QuasiSplitRegularLieOrbitRationalStatement`. The file states the
theorem and does not prove it.

## Statement

Let `F` be a field of characteristic zero, `K` an algebraic closure of `F`, and `G` an affine
group scheme of locally finite type over `F` which is quasi-split (`IsQuasiSplit G`: connected
reductive with a Borel subgroup defined over `F` that stays Borel over an algebraic closure).
Let `d : GaloisPinningData F K G` be a Galois pinning, with split maximal torus `T` of `G_K` and
roots `α_i` (`d.rootDatum.root i`). Let `t ∈ Lie(T)(K)` (an element of
`lieKernel d.toSplitPinning.torus.toGrp K`) be regular, i.e. `dα_i(t) ≠ 0` for every root, where
`dα(t)` is the `ε`-coefficient of the character value of `α` on the dual-number point `t`. Write

`Z = E(t) ∈ Lie(G)(K)`,

the image of `t` under the inclusion of `T` into `G_K` followed by the identification
`Lie(G_K)(K) ≅ Lie(G)(K)` (`Lie.kernelBaseChangeEquiv`), exactly as in the definition of
`stableToralClass`. Suppose that the adjoint `G(K)`-orbit of `Z` is stable under
`Aut(K/F)`: for every `σ`, there is `g ∈ G(K)` with `Ad(g)(σ(Z)) = Z`, where `σ(Z)` is the
coefficient action `lieKernelMapLinear G σ`. Then there are a rational element
`Y ∈ Lie(G)(F)` and `g ∈ G(K)` with `Ad(g)(Y_K) = Z`, where `Y_K` is the image of `Y` under
`lieKernelMapLinear G (Algebra.ofId F K)`.

In words: for a quasi-split group in characteristic zero, every regular semisimple adjoint
orbit over the algebraic closure that is defined over `F` has an `F`-rational point.

## Source

R. E. Kottwitz, *Transfer factors for Lie algebras*, Represent. Theory 3 (1999), 127–138,
§3.7 (p. 132) and §4.3 (pp. 134–135). In §3.7 the field `k₀` has characteristic zero with algebraic
closure `k` and `Γ = Gal(k/k₀)`; in §4.3 `G` is quasi-split with a `k₀`-splitting
`(B₀, T, {X_α})`, so that `X₊ = Σ X_α` and Kostant's section `a + X₊` are defined over `k₀`.
For regular `H ∈ t` whose image `p(H)` in `t/W` is `k₀`-rational, there is a `k₀`-rational
`Y ∈ b_∞ + X₊` with `u(Y) = p(H)`, and `Y = Ad(g)(H)` for some `g ∈ N_∞ N₀` (p. 134). Kostant's
theorem behind this is recalled in §2 (B. Kostant, *Lie group representations on polynomial
rings*, Amer. J. Math. 85 (1963)).

The hypothesis of the Lean statement is the form of "`p(H)` is `k₀`-rational" used here: since
the adjoint quotient `u : g → t/W` is defined over `F` and separates regular semisimple orbits,
`p(t)` is fixed by `Γ` exactly when the orbit of `t` is `Γ`-stable, and in characteristic zero
a `Γ`-fixed point of `t/W` is `F`-rational. The conclusion keeps only what Kottwitz's
construction gives about orbits: a rational element in the orbit of `Z`.

## Formalization choices

- The orbit is described through a tangent vector of the split maximal torus of a Galois pinning,
  as in `stableToralClass`; over the algebraically closed field `K` every regular semisimple
  element of `Lie(G)(K)` is conjugate to such a vector.
- Regularity is the nonvanishing of all root differentials, as in `ToralRegular`.
- Galois stability quantifies over all `F`-algebra automorphisms of `K`, with the coefficient
  action on `Lie(G)(K)`.
