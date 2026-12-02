# Reflection of equivalence for irreducible cuspidal subspaces

This module proves `AdelicL2CuspidalEquivalenceReflectionStatement`:

```
theorem adelicL2CuspidalEquivalenceReflection :
    AdelicL2CuspidalEquivalenceReflectionStatement
```

It first proves the statement from two further statements, which enter as explicit
hypotheses,

```
theorem adelicL2CuspidalEquivalenceReflection_of_generation_coverage
    (hgen : Langlands.Geometry.Manifold.OneParameterSubgroupGenerationStatement.{0, 0})
    (hcov : InfiniteAdelicCompactComponentCoverageStatement.{0}) :
    AdelicL2CuspidalEquivalenceReflectionStatement
```

and then applies this theorem to
`Langlands.Geometry.Manifold.oneParameterSubgroupGeneration.{0, 0}` and
`infiniteAdelicCompactComponentCoverage.{0}`, which prove the two statements. `hgen` says
that in a finite-dimensional real Lie group the values of the smooth one-parameter
subgroups generate the identity component, and `hcov` says that a maximal compact
subgroup of `G(F_∞)` meets every connected component of `G(F_∞)`.

The proof uses the joint admissibility theorem `adelicL2CuspidalJointAdmissibility`, the
general closure recovery theorem `canonicalL2ClosureRecovery_of_tupleBound`,
finite-vector smoothness `adelicL2FiniteVectorSmoothness`, enveloping stability
`adelicL2FiniteVectorEnveloping`, the bounded infinitesimal intertwining theorem
`adelicL2BoundedInfinitesimalIntertwining` and the two lemmas of
`AdelicL2OneParameterCommutation`: `starProjection_apply_comm_of_adjoint_invariant` and
`canonicalL2Commute_of_oneParameter`.

## Schur normalization

`exists_intertwining_linearIsometryEquiv`: let `ρ` be a representation of a group `M` on
a complex inner product space `E` by norm-preserving bounded operators, let `Q`, `P` be
complete subspaces, each invariant and irreducible (every closed invariant subspace of
`Q` is `0` or `Q`, and likewise for `P`), and let `T : Q → P` be a nonzero bounded operator
intertwining the restricted actions. Then there is a linear isometric equivalence
`U : Q ≃ₗᵢ P` intertwining the restricted actions.

The adjoint `T*` intertwines the restricted actions in the other direction
(`Langlands.Archimedean.adjoint_mem_boundedIntertwiners`), so `T* T` commutes with the
irreducible unitary action on `Q`. Schur's lemma for unitary representations, the first
part of `Langlands.TraceFormula.unitarySchurHilbertSum`, gives `T* T = c · 1`. Since `Q` is
nonzero (otherwise `T = 0`), `‖c‖ = ‖T* T‖ = ‖T‖²` (`norm_adjoint_comp_self`), and
`⟪T z, T z⟫ = c ⟪z, z⟫` gives `‖T z‖ = ‖T‖ ‖z‖` for every `z`. So `U = ‖T‖⁻¹ T` is a linear
isometry intertwining the actions. Its range is complete, hence closed, and invariant;
it is nonzero, so by irreducibility of `P` it is all of `P`, and `U` is an equivalence
(`LinearIsometryEquiv.ofSurjective`).

## The proof

Fix the data of the statement. `R(a)` is unitary for every `a ∈ G(𝔸_F)`
(`inner_canonicalL2RightAction`) with inverse `R(a⁻¹)`, so for every closed invariant
subspace `V` the orthogonal projection onto `V` commutes with every `R(a)`
(`starProjection_apply_comm_of_adjoint_invariant`). By Schur normalization it suffices
to find a nonzero bounded operator `S : V₁ → V₂` intertwining the right translations.

**Non-orthogonal case.** If some `x ∈ V₁` and `y ∈ V₂` have `⟪x, y⟫ ≠ 0`, let `S` be the
orthogonal projection onto `V₂` restricted to `V₁`. It intertwines the right translations,
and `S x ≠ 0`, because `⟪x, y⟫ = ⟪x, Q₂ y⟫ = ⟪Q₂ x, y⟫` with `Q₂` the projection onto `V₂`.
The isomorphism `T` is not used in this case.

**Orthogonal case: the graph.** Assume now `V₁ ⟂ V₂`, and let `Q₁`, `Q₂` be the
orthogonal projections onto `V₁`, `V₂`; then `Q₁` vanishes on `V₂` and `Q₂` on `V₁`. Write
`Vᵢfin = Vᵢ ⊓ canonicalL2FiniteSubmodule hG K` and let `Γ` be the graph
`{x + T x : x ∈ V₁fin}`, a subspace of finite vectors of `L²([G])`.

- Finite vectors are stable under `R(k)`, `k ∈ K_∞`, and under `R(l)`, `l ∈ G(𝔸_f)`,
  because the images of `ofInfinite` and `ofFinite` commute
  (`ProductSmoothVectors.finite_comm`, `AdelicGroupPoints.factors_commute`). With the
  invariance of `V₁` and the intertwining hypotheses on `T`, this makes `Γ` stable under
  `K_∞` and `G(𝔸_f)`: `R(k)(x + T x) = x' + T x'` for `x' = R(k) x`.
- Finite vectors of `Vᵢ` are smooth for `π` (`adelicL2FiniteVectorSmoothness`), and their
  real Lie derivatives are again finite vectors of `Vᵢ` (`adelicL2FiniteVectorEnveloping`
  applied to the image of `X` in the universal enveloping algebra, together with
  `SmoothVectorEnveloping.envelopingAction_ι_tmul`). By additivity of `lieDerivative` on
  smooth vectors (`lieDerivative_add`) and the Lie intertwining hypothesis on `T`, `Γ`
  consists of smooth vectors and is stable under every `lieDerivative I π X`.

**Closure recovery for the graph.** Apply `canonicalL2ClosureRecovery_of_tupleBound` to
`Γ`. For the tuple bound at an open level `L` and a matrix representation `τ` of `K_∞`,
joint admissibility of `V₁` and of `V₂` gives finite-dimensional spaces `A₁`, `A₂` of
tuples; take `A₁ ⊔ A₂`. A tuple `y` of vectors of `Γ` fixed by `L` and transforming by `τ`
splits as `y = Q₁ y + Q₂ y` (since `Q₁ (x + T x) = x` and `Q₂ (x + T x) = T x`), and `Qᵢ y`
is a tuple of vectors of `Vᵢ` with the same two properties, because `Qᵢ` commutes with
the right translations. So `y ∈ A₁ ⊔ A₂`. The conclusion is that the finite vectors of
the closure `W` of `Γ` are exactly `Γ`.

**The projection onto `W`.** Let `P` be the orthogonal projection onto `W`. By
`starProjection_apply_comm_of_adjoint_invariant`, `P` commutes with `R(k)`, `k ∈ K_∞`,
and with `R(l)`, `l ∈ G(𝔸_f)`, since these operators and their inverses preserve `Γ` and
hence `W`. Then `P` maps finite vectors into `Γ`: for a finite vector `y`, `P y ∈ W` is
again finite (its `K_∞`-translates span the image under `P` of a finite-dimensional
space, and a level fixing `y` fixes `P y`), so it lies in
`W ⊓ canonicalL2FiniteSubmodule hG K = Γ`. The skew identity
`⟪u, X v⟫ = -⟪X u, v⟫` for smooth vectors
(`SmoothFunctionalOrbit.inner_lieDerivative_eq_neg`) and the self-adjointness of `P` give,
for finite smooth vectors `x`, `y`, the weak relation `⟪P (X x), y⟫ + ⟪P x, X y⟫ = 0`:
with `u = P x`, `v = P y ∈ Γ` and `X u`, `X v ∈ Γ ⊆ W` fixed by `P`,

```
⟪P (X x), y⟫ = ⟪X x, v⟫ = -⟪x, X v⟫ = -⟪u, X v⟫ = ⟪X u, v⟫ = ⟪X u, y⟫ = -⟪u, X y⟫.
```

**Commutation with one-parameter subgroups.** For `a, b ∈ {1, 2}` the bounded operator
`Q_b ∘ P` maps into `V_b`. For a finite vector `z` of `V_a` and a finite vector `y` of
`V_b`, `⟪Q_b P (X z), y⟫ + ⟪Q_b P z, X y⟫ = ⟪P (X z), y⟫ + ⟪P z, X y⟫ = 0`, because `Q_b` is
self-adjoint and fixes `y` and `X y ∈ V_b`. So
`adelicL2BoundedInfinitesimalIntertwining`, applied to `V_a`, `V_b` and `Q_b ∘ P`, gives
`Q_b P π(c(1)) z = π(c(1)) Q_b P z` for `z ∈ V_a` and every smooth one-parameter subgroup
`c` of `G(F_∞)`. Since `P` maps into `W` and `Q₁ + Q₂` is the identity on `Γ`, hence on its
closure `W`, `P = Q₁ P + Q₂ P`; summing the four blocks, `P` commutes with `π(c(1))` on
`V₁ ⊔ V₂`.

**Commutation with `G(𝔸_F)`.** `V₁ ⊔ V₂` is invariant under all right translations, and
`P` commutes on it with `K_∞`, with `G(𝔸_f)` and with every `π(c(1))`.
`canonicalL2Commute_of_oneParameter`, with `hgen` and `hcov`, gives
`P R(a) x = R(a) P x` for every `a ∈ G(𝔸_F)` and `x ∈ V₁ ⊔ V₂`.

**A nonzero intertwiner.** Let `S` be `Q₂ ∘ P` restricted to `V₁`, as an operator into
`V₂`. It intertwines the right translations, because `P` does on `V₁` and `Q₂` does
everywhere. Finite vectors are dense in `V₁` (`subset_closure_canonicalL2FiniteVectors`)
and `V₁ ≠ 0`, so there is a nonzero finite vector `x₀ ∈ V₁`. If `S = 0`, then
`P x₀ ∈ Γ` is `x' + T x'` with `T x' = Q₂ P x₀ = 0`, so `x' = 0` since `T` is injective, and
`P x₀ = 0`. But `x₀ + T x₀ ∈ Γ ⊆ W` is fixed by `P`, so
`⟪x₀, x₀ + T x₀⟫ = ⟪P x₀, x₀ + T x₀⟫ = 0`, while `⟪x₀, T x₀⟫ = 0` by orthogonality; thus
`⟪x₀, x₀⟫ = 0`, a contradiction. So `S ≠ 0`, and Schur normalization finishes the proof.

## Source

The statement is the last assertion of Getz and Hahn, *An Introduction to Automorphic
Representations* (2024), Theorem 6.6.2, printed p. 171 (PDF p. 185), which they derive
from Theorem 4.4.10, printed p. 119 (PDF p. 134), quoted from Wallach, *Real Reductive
Groups I* (1988), Theorem 3.4.11. The graph construction is the usual way to pass from an
isomorphism of `(𝔤, K)`-modules to an intertwining operator: the closure of the graph is a
closed invariant subspace of `V₁ ⊕ V₂`. Here `V₁ ⊕ V₂` is realized inside `L²([G])` when
`V₁ ⟂ V₂`, the non-orthogonal case is handled separately by Schur's lemma, and the
invariance of the closure of the graph is proved through closure recovery, the bounded
infinitesimal intertwining theorem and the hypotheses `hgen` and `hcov`; this
implementation is specific to this module.

Registered sources `getz-hahn-2024-automorphic-representations` and
`wallach-1988-real-reductive-groups-i`.
