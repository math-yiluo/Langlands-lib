# Irreducible algebraic cuspidal submodules are finite vectors of their closures

This module proves `AdelicL2CuspidalAlgebraicRealizationStatement`:

```
theorem adelicL2CuspidalAlgebraicRealization : AdelicL2CuspidalAlgebraicRealizationStatement
```

It first proves the statement from two further statements, which enter as explicit
hypotheses,

```
theorem adelicL2CuspidalAlgebraicRealization_of_generation_coverage
    (hgen : Langlands.Geometry.Manifold.OneParameterSubgroupGenerationStatement.{0, 0})
    (hcov : InfiniteAdelicCompactComponentCoverageStatement.{0}) :
    AdelicL2CuspidalAlgebraicRealizationStatement
```

and then applies this theorem to
`Langlands.Geometry.Manifold.oneParameterSubgroupGeneration.{0, 0}` and
`infiniteAdelicCompactComponentCoverage.{0}`, which prove the two statements. `hgen` says
that in a finite-dimensional real Lie group the values of the smooth one-parameter
subgroups generate the identity component, and `hcov` says that a maximal compact
subgroup of `G(F_∞)` meets every connected component of `G(F_∞)`. They are passed on to
two theorems:

- `adelicL2CuspidalAlgebraicIrreducibility_of_generation_coverage` says that the finite
  vectors of an irreducible closed invariant subspace of the cuspidal subspace form an
  irreducible `(𝔤, K_∞) × G(𝔸_f)`-module.
- `adelicL2CuspidalMultiplicityComparison_of_generation_coverage` says, for such a
  subspace `V`, that restriction to `V_fin` is a linear equivalence from
  `subspaceBoundedIntertwiners (Set.range R) V S` onto the module maps from `V_fin` into
  the smooth finite cuspidal vectors. Here `R` is the action of `G(𝔸)` on `L²([G])` by
  bounded right translations and `S` is the cuspidal subspace. The domain consists of
  the bounded operators `V → L²([G])` that intertwine every `R(g)` and take all their
  values in `S`, that is, the bounded intertwiners `V → S`.

The proof also uses the following results:

- the discrete decomposition `canonicalFullAEL2CuspidalDiscreteDecomposition` and the
  Hilbert space lemma `eq_sum_starProjection_of_dense` from
  `AdelicL2CuspidalDiscreteDecomposition`;
- `starProjection_apply_comm_of_adjoint_invariant` from
  `AdelicL2OneParameterCommutation`;
- the density of finite vectors `subset_closure_canonicalL2FiniteVectors`;
- `SmoothIntertwiner.lieDerivative_map`;
- for the auxiliary theorem below, the unitary Schur lemma `TraceFormula.unitarySchurHilbertSum`,
  the restricted action `TraceFormula.IsotypicTrace.restrictAction` with
  `restrictAction_inner` and `restrictAction_irreducible`, and
  `Archimedean.adjoint_mem_boundedIntertwiners`.

## Schur's lemma for an intertwiner out of an irreducible subspace

`exists_adjoint_comp_eq_smul_of_irreducible` concerns a representation `ρ` of a group `Γ`
on a complex Hilbert space `E` by norm-preserving bounded operators, a closed invariant
subspace `Q` that is irreducible (every closed invariant subspace of `Q` is `0` or `Q`),
and a bounded operator `T : Q → E` intertwining the restriction of `ρ` to `Q` with `ρ`.
It gives `c ∈ ℂ` such that:

1. `T* T z = c z` for every `z ∈ Q`;
2. the adjoint `T* : E → Q` intertwines `ρ` with its restriction to `Q`;
3. `‖T z‖ = ‖T‖ ‖z‖` for every `z ∈ Q`.

The operators `ρ(a)` preserve inner products. So the restriction of `ρ` to `Q` is a
unitary irreducible representation, and `T*` intertwines (part 2,
`Archimedean.adjoint_mem_boundedIntertwiners`). Hence `T* T` is a bounded endomorphism of
`Q` commuting with the restricted action, and the unitary Schur lemma makes it a scalar
`c` (part 1). If `Q ≠ 0`, the C*-identity `‖T* T‖ = ‖T‖²` gives `|c| = ‖T‖²`. Then
`‖T z‖² = ⟨T* T z, z⟩ = c ‖z‖²`, and taking absolute values gives part 3. If `Q = 0`,
part 3 is trivial.

## The proof

Fix the data of the statement and the subspace `M`. Write `E = L²([G])`, `R` for the right
translations by bounded operators and `π` for their restriction to `G(F_∞)`. Write `S` for
the cuspidal subspace and `Fn = canonicalL2FiniteSubmodule hG K` for the finite vectors.
Call a subspace *stable* if it is stable under `R(k)` for `k ∈ K_∞`, under `R(l)` for
`l ∈ G(𝔸_f)` and under the `lieDerivative I π X`.

**Preliminaries.**

- Each `R(a)` is unitary with inverse `R(a⁻¹)`, so the orthogonal projection onto a closed
  invariant subspace commutes with every `R(a)`
  (`starProjection_apply_comm_of_adjoint_invariant`).
- A bounded operator commuting with every `R(a)` maps `Fn` into `Fn` (it maps the span of
  the `K_∞`-translates of a vector onto that of its image, and a level fixing the vector
  fixes its image), and it commutes with `lieDerivative I π X` on smooth vectors
  (`SmoothIntertwiner.lieDerivative_map`).
- `lieDerivative I π X 0 = 0`.

**A summand onto which `M` projects.** Choose `x₀ ≠ 0` in `M`.
`canonicalFullAEL2CuspidalDiscreteDecomposition` gives a set `A` of pairwise orthogonal
irreducible closed invariant subspaces of `S` whose sum is dense in `S`. Some `P ∈ A` has
`Q_P x₀ ≠ 0`, where `Q_P` is the orthogonal projection onto `P`: otherwise
`eq_sum_starProjection_of_dense`, applied with the empty set of summands, gives `x₀ = 0`.

**The projection maps `M` bijectively onto `P_fin = P ⊓ Fn`.** Let `Φ = Q_P` restricted
to `M`.

- *Injective.* `ker Φ` is a stable subspace of `M`, because `Q_P` commutes with the
  `R(a)` and, on the smooth vectors of `M`, with the Lie derivatives. It does not contain
  `x₀`. The minimality of `M` makes it `0`.
- *Onto `P_fin`.* The image `Φ(M)` lies in `P`, and in `Fn` because `Q_P` preserves `Fn`.
  It is stable for the same reasons. It contains `Q_P x₀ ≠ 0`. By
  `adelicL2CuspidalAlgebraicIrreducibility_of_generation_coverage`, `P_fin` is
  algebraically irreducible, so `Φ(M) = P_fin`.

So `Φ` is a linear equivalence `Ψ : M ≃ P_fin`. Let `ψ : P_fin → E` be `Ψ⁻¹` followed by
the inclusion of `M`.

**`ψ` is a module map.** Its values lie in `M`, hence in `S ⊓ Fn` and among the smooth
vectors. If `y, y' ∈ P_fin` and `y' = O y`, with `O` an `R(k)`, an `R(l)` or a
`lieDerivative I π X`, then `O(ψ y)` lies in `M` and `Q_P(O(ψ y)) = O(Q_P(ψ y)) = O y = y'`.
Injectivity of `Φ` gives `ψ y' = O(ψ y)`. So `ψ` lies in the space
`subspaceSmoothIntertwiners I π 𝒦 P_fin (S ⊓ Fn)` of the multiplicity statement, where
`𝒦` is the set of the `R(k)` and the `R(l)`.

**`ψ` extends to a bounded intertwiner.**
`adelicL2CuspidalMultiplicityComparison_of_generation_coverage`, applied to `P`, gives a
linear equivalence `e` onto these module maps from
`subspaceBoundedIntertwiners (Set.range R) P S`. This is the space of bounded intertwiners
`P → E` with range in `S`. The value of `e` at such an operator is its restriction to
`P_fin`. Let `T : P → E` be the underlying operator of the preimage of `ψ` under `e`. It
is a bounded operator into `E` that intertwines the right translations, and
`T y = ψ y` for `y ∈ P_fin`. Since `ψ(Ψ x₀) = x₀ ≠ 0`, `T ≠ 0`.

**`T` is a multiple of an isometry.** The auxiliary theorem gives `c` with `T* T = c`, the
intertwining of `T*`, and `‖T z‖ = ‖T‖ ‖z‖`. Moreover `c ≠ 0`: otherwise
`‖x₀‖² = ‖T(Ψ x₀)‖² = ⟨T* T (Ψ x₀), Ψ x₀⟩ = 0`. Let `s = ‖T‖⁻¹`. Then `U = s T` is a
linear isometry `P → E`, and it intertwines the right translations.

**The range `W` of `U` is the closure of `M`.**

- `W` is closed, since `U` is an isometry and `P` is complete.
- `W` is invariant, since `U` intertwines.
- `M ≤ W`: for `x ∈ M`, `x = ψ(Ψ x) = T(Ψ x) = U(s⁻¹ Ψ x)`.
- `W ≤ closure M`. Let `T̄ = s · T ∘ (orthogonal projection onto P)`, a bounded operator on
  `E` that agrees with `U` on `P`. It maps every finite vector `w` of `P` to
  `s ψ w ∈ M`. The finite vectors of `P` are dense in `P`
  (`subset_closure_canonicalL2FiniteVectors`), and the preimage of `closure M` under `T̄`
  is closed. So `T̄` maps all of `P` into `closure M`.

Hence `closure M = W`.

**`W` is irreducible.** `W ≠ 0`, since it contains `x₀`. Let `W' ≤ W` be closed and
invariant. Let `Ū = U ∘ (orthogonal projection onto P)`. The subspace
`P ⊓ Ū⁻¹(W')` is closed and invariant, and for `z ∈ P` it contains `z` exactly when
`U z ∈ W'`. The irreducibility of `P` makes it `0` or `P`. Since every vector of `W'` is
some `U z`, this gives `W' = 0` or `W' = W`.

**The finite vectors of `W` are `M`.** `M ≤ W ⊓ Fn`, since `M ≤ W` and `M ≤ Fn`.
Conversely, let `U z ∈ Fn` with `z ∈ P`. The operator `B = T*` followed by the inclusion
of `P` commutes with every `R(a)`, so it preserves `Fn`. It maps `U z` to `s c z`. As
`s c ≠ 0`, `z ∈ Fn`, so `z ∈ P_fin`. Then `U z = s ψ z ∈ M`.

So `closure M = W` is an irreducible closed invariant subspace, and
`closure M ⊓ Fn = M`.

## Source

The statement is the surjectivity in the last assertion of Getz and Hahn, *An Introduction
to Automorphic Representations* (2024), Theorem 6.5.3, restated as Theorem 9.7.3, printed
pp. 169 and 265 (PDF pp. 183 and 277): every cuspidal automorphic representation arises as
the space of `K`-finite vectors of a discrete cuspidal automorphic representation. It is
taken in the `L²` orbit-smooth form of `AdelicL2CuspidalAlgebraicRealizationStatement`,
whose Markdown page explains the correspondence with the book.

Getz and Hahn prove the surjectivity in the paragraph leading to (9.42), printed
pp. 265–266 (PDF pp. 277–278), and conclude with the final sentence of the proof of
Theorem 9.7.3, printed p. 267 (PDF p. 279). A cuspidal automorphic representation `π`
realized as a subspace `W` of `A_cusp^{A_G}` has a nonzero projection to the isotypic
subspace `L²_cusp(σ)` of some discrete cuspidal automorphic representation `σ`
(Corollary 9.1.3, printed p. 241, PDF p. 253). The preceding paragraph of the proof, which
rests on Theorem 6.6.4 (printed p. 172, PDF p. 186), then gives `π ≅ σ` and
`W ≤ L²_cusp(π)`.

The proof here follows the same route to a single irreducible summand `P` of the
decomposition, with the following substitutions:

- algebraic irreducibility of `P_fin`
  (`adelicL2CuspidalAlgebraicIrreducibility_of_generation_coverage`), in place of the
  irreducibility of `V_fin` in Theorem 6.6.2 (printed pp. 170–171, PDF pp. 184–185), on
  which Theorem 6.6.4 rests;
- the multiplicity comparison and the unitary Schur lemma, in place of the comparison of
  isomorphism types in Theorem 6.6.4;
- density of finite vectors (`subset_closure_canonicalL2FiniteVectors`, in
  `AdelicL2FiniteVectorDensity`), for the density assertion of Lemma 9.7.2 (printed p. 264,
  PDF p. 276).

These give the stronger conclusion that `M` itself is the space of finite vectors of the
closed subspace `closure M`, not only isomorphic to `P_fin`.

Registered source `getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
