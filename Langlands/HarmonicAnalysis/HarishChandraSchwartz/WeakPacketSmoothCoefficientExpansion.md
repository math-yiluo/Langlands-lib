# Finite smooth coefficient expansions of weak packets

Waldspurger VI.3, p. 304, writes a smooth family of weak coefficients as a finite sum of fixed coefficient vectors with smooth scalar amplitudes on their transported unitary tori. `exists_smoothCoefficientExpansion_of_dense` performs this step for a finite collection of branches supplied as finite smooth tensor families.

## Statement

The data are:

- a topological group `M` and a family `ν` of homomorphisms from `M` to the positive reals; the unitary unramified characters of `M` for `ν` form a topological group, identified by a homeomorphic group isomorphism `e` with a finite product of circles `J → Circle`;
- a monoid `X` of parameters equipped with a topology (no continuity of multiplication is assumed), and a finite index set `W` of branches;
- for each branch `s`, a smooth complex representation `A s` of `M`, a continuous monoid homomorphism `θ s` from `X` to the unitary unramified characters, and a family `B s` of elements of the coefficient tensor product of `A s` (vectors tensored with smooth dual vectors) indexed by the circle torus, which is finite smooth: a finite sum of fixed tensors, each multiplied by a scalar function on the finite product of circles that is smooth, in the sense that its pullback to real-angle coordinates `J → ℝ` is infinitely differentiable;
- a dense subset `D` of `X` and a function `f` from `X × M` to `ℂ`, continuous in the parameter for each fixed `m`, such that for `x` in `D` and every `m`, `f x m` is the sum over branches of `(θ s x)(m)` times the coefficient of `B s (e (θ s x))` at `m`.

The theorem gives finitely many indices `k`, a branch `s k` for each, scalar functions `φ k` on the unitary characters with `φ k ∘ e⁻¹` smooth on the finite product of circles in the same real-angle sense, and fixed coefficient tensors `c k` of `A (s k)`, such that for every `x` in `X` and every `m`, `f x m` is the sum over `k` of `φ k (θ (s k) x)` times `(θ (s k) x)(m)` times the coefficient of `c k` at `m`. Each summand keeps the original branch's representation and its character transport.

## Proof

The proof expands each supplied family in fixed coefficient tensors and reindexes the finitely many pairs of a branch and a term. Linearity of the coefficient map distributes it over the finite sums, so the two expressions agree on `D`. The right-hand side is continuous in `x`: each amplitude is continuous, `θ (s k)` is continuous, and evaluation of a character at a fixed group element is continuous. Two continuous functions that agree on a dense set are equal, which extends the identity to every parameter. The resulting finite sum has the scalar character factor needed for the Fourier estimate on each Levi packet.
