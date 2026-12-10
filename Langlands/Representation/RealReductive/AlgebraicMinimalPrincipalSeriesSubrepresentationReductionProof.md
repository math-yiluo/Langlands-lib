# Proof of the reduction of the algebraic subrepresentation theorem

`Langlands.RealReductive.algebraicMinimalPrincipalSeriesSubrepresentationReduction` proves
`AlgebraicMinimalPrincipalSeriesSubrepresentationReductionStatement`. The statement says that
three inputs imply `AlgebraicMinimalPrincipalSeriesSubrepresentationStatement`:

- the finite nonzero nilradical quotient `CasselmanNilradicalQuotientStatement`;
- admissibility from an infinitesimal character, `CentralCharacterAdmissibilityStatement`;
- Frobenius reciprocity for a minimal principal series, `MinimalPrincipalSeriesFrobeniusStatement`.

The implication says that, in inner type and for a minimal parabolic pair `P = M A N`, every
irreducible `(𝔤_ℂ, K)`-module `X` with an infinitesimal character embeds in the Harish-Chandra
module of a principal series induced from irreducible unitary data `(σ, ν)`. The route is the one
Wallach indicates in the first paragraph of 3.8.3 of *Real Reductive Groups I* (1988), printed
p. 98, which derives the subrepresentation theorem from Theorem 3.8.3, Lemma 3.8.2 and
Corollary 3.7.2. The details below are those of the Lean proof.

## Route

1. **Finite generation and admissibility.** `X` is finitely generated
   (`GKModule.isFinitelyGenerated_of_isIrreducible`, module `IrreducibleGKFiniteGeneration`).
   With its infinitesimal character, the admissibility input makes it admissible.
2. **The nilradical quotient.** The nilradical-quotient input, applied to the nonzero, finitely
   generated, admissible `X`, gives that `Q = X ⧸ 𝔫_ℂ X` is finite-dimensional and nonzero.
3. **Actions on `Q`.** For a minimal pair, `M ⊆ K`
   (`ParabolicPair.mem_maximalCompact_of_mem_zeroLeviSubgroup`, module
   `MinimalParabolicZeroLeviCompact`). This gives the homomorphism
   `ParabolicPair.zeroLeviToCompact : M →* K`, which is continuous and lands in `Z_G(A)`. By the
   module `NilradicalQuotientAction`:
   - `M` acts on `Q` (`GKModule.nilradicalQuotientZeroLevi`, built with `quotientEndHom`, the
     action of a monoid on a quotient by an invariant subspace);
   - each `H ∈ 𝔞` acts on `Q` through `1 ⊗ H` (`GKModule.nilradicalQuotientSplit`);
   - the operators of `𝔞` commute with those of `M` and with each other
     (`GKModule.commute_nilradicalQuotientSplit_zeroLevi`,
     `GKModule.commute_nilradicalQuotientSplit`);
   - `H ↦ 1 ⊗ H` is additive and real-homogeneous
     (`GKModule.nilradicalQuotientSplit_add`, `GKModule.nilradicalQuotientSplit_smul`).
4. **An irreducible quotient with a character of `𝔞`**
   (`GKModule.exists_maximal_nilradicalQuotient`). Let `S` be the set of all these operators. By
   `Langlands.exists_maximal_invariant_submodule` there is a proper `S`-invariant subspace `U`
   of `Q`, maximal among proper `S`-invariant subspaces. Schur's lemma modulo `U`
   (`Langlands.exists_smul_sub_mem_of_maximal_invariant`) gives a scalar `μ(H)` with
   `H q - μ(H) q ∈ U` for all `q`. To see that `μ` is real-linear, take `q₀ ∉ U`: the combination
   `(μ(H + H') - μ(H) - μ(H')) q₀` lies in `U`, and so does
   `(μ(r H) - r μ(H)) q₀`, so both coefficients vanish. Since `𝔞` acts on `Q ⧸ U` by scalars, a
   subspace `W ⊇ U` is `S`-invariant as soon as it is `M`-invariant. So `U` is maximal among
   proper `M`-invariant subspaces.
5. **The inducing representation** (`GKModule.exists_injective_intertwiner_of_maximal`). `M` is
   compact (`ParabolicPair.compactSpace_zeroLeviSubgroup`). Its matrix coefficients on `Q ⧸ U`
   are continuous, because those of `K` on `X` are (the continuity condition of
   `RealReductiveGroup.IsGKModule`). So `exists_unitary_hilbertRepresentation_of_compact`
   (module `CompactFiniteDimensionalUnitary`) gives a finite-dimensional unitary
   `HilbertRepresentation` `σ` of `M`, in the universe `w'`, with an isomorphism
   `e : Q ⧸ U ≃ σ.Space` that intertwines the actions. `σ` is irreducible: the preimage in `Q`
   of a closed invariant subspace `W` of `σ` contains `U` and is `M`-invariant, so by maximality
   it is `U` or `Q`, and then `W` is `0` or `σ.Space`.
6. **Frobenius reciprocity.** Put `ν = μ - ρ` (with `ρ = P.rho` viewed in `ℂ`), let `d` be the
   `MinimalPrincipalSeriesData` `(σ, ν)`, and let `S` be the composite
   `X → Q → Q ⧸ U → σ.Space`. Then `S` kills `(1 ⊗ Y) x` for `Y ∈ 𝔫`, since these vectors lie in
   `𝔫_ℂ X`. It intertwines `M` with `σ`. And `S((1 ⊗ H) x) = μ(H) S(x) = (ν(H) + ρ(H)) S(x)`.
   Take for the Harish-Chandra module of `d` the smooth `K`-finite vectors with the restricted
   `K`-action and the differentiated action (`harishChandraKAction`, `harishChandraLieAction`,
   `isHarishChandraModuleOf_harishChandra`). The Frobenius input gives an intertwiner `T` from
   `X` to it with `T x (k) = S(k⁻¹ x)` for almost every `k ∈ K`.
7. **Injectivity.** The kernel of `T` is stable under `K` and `𝔤_ℂ`, so by irreducibility it is
   `0` or `X`. Suppose it were `X`. `S` is surjective onto the nonzero `σ.Space`, so some `x` has
   `S(x) ≠ 0`. Then `k ↦ S(k⁻¹ x)` vanishes almost everywhere, because `T x = 0`. This function is
   continuous (`continuous_of_forall_linearMap_comp`: its linear coordinates are matrix
   coefficients of `X`). The normalized Haar measure of `K` charges open sets, so the function
   vanishes everywhere, and its value at `k = 1` is `S(x) ≠ 0`, a contradiction. Hence `T` is
   injective.

## Universes

`X` lives in universe `w` and the inducing space of `σ` in the independent universe `w'`, as in
the target statement. The unitary model of step 5 places `σ.Space` in `w'` by a Euclidean space
indexed by `ULift.{w'} (Fin n)`.
