# Finite length of the Jacquet module

`JacquetModuleFiniteLengthStatement` says that Wallach's Jacquet module `j(X) = X^*[𝔫]`
(module `Langlands.Representation.RealReductive.JacquetModule`) of a finitely generated
admissible `(𝔤_ℂ, K)`-module is a `𝔤_ℂ`-module of finite length. The file states the
proposition and does not prove it.

## The Lean statement

For a linear real reductive group `R` of inner type, a minimal parabolic pair `P` and a
`(𝔤_ℂ, K)`-module `X` with `X.IsAdmissible` and `X.IsFinitelyGenerated`:

1. `X.IsLieStableDual (X.jacquetModule P)`: the Jacquet module is stable under the
   transposed operators `λ ↦ λ ∘ π(Y)`, `Y ∈ 𝔤_ℂ`, so it is a `𝔤_ℂ`-submodule of the
   contragredient action on the algebraic dual;
2. `WellFoundedLT (X.JacquetSubmodules P)` and `WellFoundedGT (X.JacquetSubmodules P)`:
   the `𝔤_ℂ`-stable subspaces of `X.jacquetModule P`, ordered by inclusion, satisfy the
   descending and the ascending chain conditions.

The two chain conditions together are finite length of the `𝔤_ℂ`-module `j(X)`, in the
same form as `GKModule.HasFiniteLength`.

## Source

Wallach, *Real Reductive Groups I* (1988), Lemma 4.1.4, printed pp. 110–111. The first
assertion of the lemma is that `V^*[𝔫]` is a `𝔤`-submodule of `V^*` for every `𝔤`-module
`V`: by Lemma 2.2.6 (1) there is `p` with `(ad 𝔫)^p 𝔤 = 0`, so `𝔫^k μ = 0` implies
`𝔫^{k+p} 𝔤 μ = 0`. This gives item 1. The second assertion is that `V^*[𝔫]` lies in
Wallach's class `𝒴` of `(𝔤, ⁰M)`-modules when `V` is finitely generated and admissible;
Lemma 4.1.3 (printed pp. 109–110) shows that a module of `𝒴` has finite length as a
`U(𝔤)`-module, and the proof of Theorem 4.2.1 (printed p. 112) cites Lemma 4.1.4 for
exactly this, which is item 2.

Wallach's proof of Lemma 4.1.4 checks the three conditions of Lemma 4.1.3 (2) for
`V^*[𝔫]`: finitely many generalized infinitesimal characters (from the finiteness of `Z(𝔤)`
over `Z_G(𝔤)` and the Harish-Chandra isomorphism); `dim U(𝔭)μ < ∞`, since by Corollary 3.7.2
each `(V/𝔫^k V)^*` is a finite-dimensional `(𝔭, ⁰M)`-submodule of `V^*`; and finite
dimensional generalized `𝔞`-weight spaces, by a weight argument with an `H ∈ 𝔞` that is
large on the roots of `𝔫`. The proof of Lemma 4.1.3 itself uses the finiteness of the set
of weights with a given infinitesimal character (Theorem 3.2.4). In Wallach, `𝔫` is the
nilradical of a minimal parabolic subalgebra and the group is a real reductive group in his
sense; the hypotheses `P.IsMinimal` and `R.IsInnerType` record this setting.
