# The clique Euler characteristic of the orbits of a contracting automorphism

This module states a finite combinatorial proposition and does not prove it. It is the
abstract form of the Euler characteristic computation of block (ii) of the note
`notes/harmonic-analysis/inner-form-identity-germ-euler-poincare.md`.

## Definitions

- `Langlands.Combinatorics.orbitSetoid σ`, for an order automorphism `σ : P ≃o P` of a
  preorder, relates `x` and `y` when `y = σ^k x` for some integer `k` (the power is taken in
  the group of order automorphisms).
- `Langlands.Combinatorics.OrbitAdjacent σ o o'` holds for two orbits `o`, `o'` when there are
  `x ∈ o` and `y ∈ o'` with `y < x` and `σ x < y`. When `σ x < x` for all `x`, this relation is
  symmetric (replace `(x, y)` by `(y, σ x)`) and irreflexive.
- `Langlands.Combinatorics.cliqueEulerCharacteristic adj`, for a relation `adj` on a finite
  type `α`, is the integer `∑ (-1)^(|S| - 1)`, summed over the nonempty finite sets `S ⊆ α`
  whose distinct elements are pairwise related (`Set.Pairwise`). For a symmetric relation this
  is the Euler characteristic of the clique (flag) complex of the graph `adj`.

## Statement

`Langlands.Combinatorics.OrbitCliqueEulerCharacteristicStatement` (universe `u`) says: let `P`
be a nonempty join-semilattice and `σ` an order automorphism of `P` such that

- `σ x < x` for every `x`, and
- for all `x` and `y` there is `k : ℕ` with `σ^k x ≤ y`.

If the orbits of the integer powers of `σ` form a finite type, then the clique Euler
characteristic of `OrbitAdjacent σ` is `1`. The statement quantifies over the `Fintype`
instance on the quotient; the sum does not depend on it.

## Intended application and origin

Let `D` be a central division algebra of reduced degree `d` over a nonarchimedean local field
`K` with uniformizer `ϖ_D`, `V = D^m`, and `Y` an integral regular elliptic endomorphism of `V`:
`K[Y]` is a field of degree `[K[Y] : K] = m d`, and the minimal polynomial of `Y` has integral
coefficients. Take for `P` the `𝔬_D`-lattices `L ⊆ V` with `Y L ⊆ L`, ordered by inclusion (sums
are joins), and for `σ` right multiplication by `ϖ_D`. Then `L ϖ_D ⊊ L`, every lattice contains a
`ϖ_D`-multiple of every other, and the orbits are the `ϖ_D`-classes of `Y`-stable lattices. The
application uses two further facts, which need both hypotheses on `Y`: some lattice is
`Y`-stable (by integrality), so `P` is nonempty, and there are only finitely many orbits (by the
maximal degree). Field generation alone gives neither: for `m = 1`, `D = K` and `Y = ϖ_K⁻¹` no
lattice is stable, and for `Y = 0` on `K²` the lattices `ϖ_K^k 𝒪_K ⊕ ϖ_K^{-k} 𝒪_K` represent
infinitely many orbits. A set of orbits
is pairwise adjacent exactly when it has representatives
`L_0 ⊋ L_1 ⊋ ⋯ ⊋ L_k ⊋ L_0 ϖ_D`, that is, when it is the set of classes in a periodic lattice
chain, so the clique complex is the complex of hereditary orders containing `Y`. The block (ii)
statement is that its Euler characteristic is `1`.

## Proof sketch (from the note's cone argument)

Fix `M ∈ P`. Each orbit has a unique normalized representative `L` with `L ≤ M` and
`L ≰ σ M`; put `δ(L) = min {j : σ^j M ≤ L}`, so `δ(L) = 0` only for `L = M`. Remove orbits
one at a time, each time an orbit `v = [L]` with `δ(L) = δ` maximal among the remaining ones
and `L` maximal among the remaining normalized representatives with that `δ`. The element
`A = L ⊔ σ^(δ-1) M` is normalized, has `δ(A) < δ`, and satisfies `σ A < L < A`. Every
remaining orbit adjacent to `v` is `[A]` or adjacent to `[A]`: a neighbour has a
representative `N` with `σ L < N < L`, and `N = σ^i N₀` with `N₀` normalized and `i ≥ 0`.
If `i = 0`, then `δ(N) ≥ δ`, so `δ(N) = δ` by maximality, `σ^δ M ≤ N` and `σ A < N < A`. The
case `i ≥ 2` is impossible, since then `L < σ⁻¹ N ≤ σ M`. If `i = 1`, then `L < N₀`, the
maximality of `L` gives `δ(N₀) < δ`, so `A ≤ N₀` and `σ N₀ = N < A`. Hence the link of `v` is a cone with apex
`[A]`, the cliques through `v` cancel in pairs, and removing `v` does not change the sum. The
process ends with the single orbit `[M]`, whose sum is `1`.

The Lean declaration is a `Prop`-valued `def`; the module introduces no axiom or theorem.
