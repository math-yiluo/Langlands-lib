# Existence of Chevalley–Steinberg systems for a Galois-compatible pinning

Source: Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`:
Remark 2.9.6, printed p. 114 (PDF p. 145); Proposition 2.9.11, printed
pp. 115–116 (PDF pp. 146–147); Definition 2.9.12, Fact 2.9.13 and Lemma
2.9.14, printed pp. 116–117 (PDF pp. 147–148); Definition 2.9.15, printed
p. 117 (PDF p. 148). The 1 November 2024 corrections,
`kaletha-prasad-2024-corrections`, have no entry for §2.9.

The notions used are those of the module `ChevalleySteinbergSystem`:
`SplitPinning.IsChevalleySystem`, and for a Galois-compatible pinning `P`
the conditions `RefinesPinning`, `IsGaloisStableUpToSign` and
`IsChevalleySteinbergSystem`. Its Markdown page explains how these
conditions on root parametrizations express KP's conditions on root vectors.

## Statement

`QuasiSplitChevalleySteinbergSystemStatement` quantifies over fields `k` and
`K` with `K/k` finite Galois, a group `G` over `k` with affine structure
morphism, and a Galois-compatible pinning
`P : GaloisCompatiblePinningData k K G`: a split pinning of the base change
of `G` to `K` (so `G` becomes split connected reductive over `K`) whose torus
descends to `k`, with a Galois action on the simple roots and compatible
pinning vectors and simple-root maps. A family `x` assigns a root
parametrization `x_α` of the split pinning over `K` to every root `α`. The
statement asserts three things.

1. **Fact 2.9.13.** Every Chevalley system `x` that refines the weak
   Chevalley system of the pinning (`RefinesPinning`) is Galois stable up to
   sign: `σ(x_α(1)) = x_{σα}(±1)` for every Galois element `σ`. In KP's
   terms, the weak Chevalley system attached to the pinning is a weak
   Chevalley–Steinberg system.
2. **Lemma 2.9.14, for this weak Chevalley system.** For every such `x`
   there is a Chevalley–Steinberg system `y` (Definition 2.9.15) with
   `y_α(1) = x_α(1)` or `y_α(1) = x_α(1)⁻¹` for every root `α`: `y` refines
   the same weak Chevalley system.
3. There is a Chevalley–Steinberg system that refines the weak Chevalley
   system of the pinning. This combines 2 with the existence of a Chevalley
   system refining it: by Proposition 2.9.11(1) the pinning extends to a
   weak Chevalley system, and by Remark 2.9.6 the vectors `-w(X_α) X_α` with
   `[X_α, -w(X_α) X_α] = H_α` lie in it, so a choice of signs on the
   positive roots gives a Chevalley system.

## Relation to the source

KP state §2.9(c) for a semisimple, simply connected, quasi-split group and
the Galois group of a separable closure. The statement allows a connected
reductive group with a Galois-compatible pinning over a finite Galois
extension `K`: the conditions concern root subgroups, the points `w(X_α)`
and the Galois action on them, all of which come from the simply connected
cover of the derived group. The definitions quantify over the
`k`-automorphisms `K ≃ₐ[k] K`. Since `K/k` is Galois, these form `Gal(K/k)`,
and `Θ` acts on data over `K` through its surjection onto `Gal(K/k)`, so
the conditions are KP's (see the Markdown page of `ChevalleySteinbergSystem`
for a non-normal extension where they differ).

Lemma 2.9.14 is stated for every weak Chevalley–Steinberg system, that is,
every Galois-invariant weak Chevalley system. In that generality it fails.
Take `G = SL₂` over a field `k` of characteristic not two, a nonsquare `d`,
`K = k(√d)` and the root parametrizations `x_a(c)`, the upper unitriangular
matrix with entry `c√d`, and `x_{-a}(c)`, the lower one with entry `c/√d`.
They form a Chevalley system, and the nontrivial `σ` sends `x_a(1)` to
`x_a(1)⁻¹`, so it is Galois stable up to sign. The root `a` is of type R1
and is fixed by `σ`, but `σ(y_a(1)) = y_a(1)⁻¹ ≠ y_a(1)` for both sign
choices `y_a(1) = x_a(1)^{±1}`, so no refinement has property (1) of the
lemma. KP's proof rests on the fact that `Θ_ã` acts trivially on
`g_ã(k_ã)` for a root `ã` of type R1 or R2; it needs the vectors `±X_ã` of
the weak system to lie in `g_ã(k_ã)`, which fails in the example
(`X_a = √d · E`). It holds for the weak Chevalley system attached to a
pinning defined over `k`, which is the system of Fact 2.9.13 and the one
used afterwards. The statement therefore asserts
the lemma for that system (part 2). For it, a root `ã` lifting a
nondivisible relative root `a` is carried by an element `w` of the Weyl
group fixed by the Galois action to a lift of a simple relative root, which
is a simple absolute root. The lift `n(w)` of Proposition 2.9.11(3) is fixed
by the Galois action (Fact 2.9.13) and carries the pinning vector of that
simple root, which is fixed by its stabilizer, to `±X_ã`. Since
`Θ_ã = Θ_{w⁻¹ã}`, the vector `X_ã` is fixed by `Θ_ã`.

The module states these assertions and does not prove them.
