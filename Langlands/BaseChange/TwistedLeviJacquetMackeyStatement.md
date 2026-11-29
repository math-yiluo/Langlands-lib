# Mackey relations on the proper twisted induction span of a Levi product

The module `Langlands.BaseChange.TwistedLeviJacquetMackeyStatement` states the
twisted Mackey relations of Rogawski (1988), Lemma 8.2 and §9, for the Levi
products `M_B = ∏ᵢ GL_{Bᵢ}(E)` of `GL_n(E)`, on the span of the twisted
characters of proper inductions. It defines the block filtration of that span
and proves that its level zero is the whole span. It states
`TwistedLeviJacquetMackeyStatement` and does not prove it. All declarations
are in the namespace `Langlands.BaseChange.TwistedLeviPaleyWiener`.

## Setting

`TwistedLeviJacquetMackeyStatement.{u', v', z'} : Prop` has the field, measure
and test-map preamble of `TwistedLeviJacquetDescentStatement` in
`Langlands.BaseChange.TwistedLeviPaleyWienerStatements`. Here `F : Type u'` is
a nonarchimedean local field of characteristic zero. `E : Type v'` is a field
with an `F`-algebra structure and the module topology, and `σ : E ≃ₐ[F] E`
and `l n : ℕ` satisfy `IsCyclicAlgebra σ l`. Every Levi product `C.Levi E`
carries its Borel σ-algebra and the instances `levi_t2Space_of_finite`,
`levi_locallyCompactSpace_of_finite` and
`levi_totallyDisconnectedSpace_of_finite`. The family `μs` assigns an
arbitrary Haar measure to every Levi product. There is no hypothesis `n > 0`
or `l > 1`, so the rank-zero case and the trivial extension are included. The
carrier universe `z'` is independent of the universes `u'` of `F` and `v'` of
`E`.

For a block shape `B : BlockShape n`, `ProperRefinement E B` is the type of
block shapes `C` with `C.parabolic E ≤ B.parabolic E` and
`B.length < C.length`: the refinements of `B` into more blocks, whose Levi
products are the proper standard Levi subgroups of `M_B`. The import
`Langlands.Representation.CuspidalSupport.FiniteBlockShapes` provides
`Finite (BlockShape n)`, so this type is finite.

The statement takes families, indexed by `C : ProperRefinement E B`, of
linear maps

- `CT C : SchwartzBruhat (M_B) →ₗ[ℂ] SchwartzBruhat (M_C)` with
  `IsLeviInductionTransfer σ B (μs B) C.1 (μs C.1) (CT C)`: composing the
  twisted character of an admissible σ-pair `(Ξ, A)` of `M_C` with `CT C`
  gives the twisted character of its unnormalized smooth induction
  `Ind_{relParabolic E B C}^{M_B} (Ξ ∘ relProjection E B C)` with the
  intertwiner `relInducedSigmaIntertwiner σ B C Ξ A`
  (`Langlands.BaseChange.TwistedLeviPaleyWiener`);
- `L C : SchwartzBruhat (M_C) →ₗ[ℂ] SchwartzBruhat (M_B)` with
  `IsLeviJacquetTransfer σ C.2.1 (μs B) (μs C.1) (L C)`: composing the twisted
  character of an admissible finite-length σ-pair `(ρ, A)` of `M_B` with `L C`
  gives the twisted character of its unnormalized relative Jacquet module
  `relJacquet C.2.1 ρ` with `relJacquetSigmaIntertwiner σ C.2.1 A`
  (`Langlands.BaseChange.TwistedLeviJacquetTraceRealizationStatement`).

The space `U = leviProperInducedSpan σ B (μs B)` of
`Langlands.BaseChange.TwistedLeviPaleyWiener` is the complex span, in
`Distribution (M_B)`, of the twisted characters of these inductions for proper
refinements `C` and irreducible admissible `Ξ` on carriers in `Type z'`.

## The block filtration

For `C : ProperRefinement E B`:

- `leviInducedTracesFrom σ B μ C` is the set of generators of `U` induced
  from `C`: the twisted characters
  `twistedDistribution μ _ hI (relInducedSigmaIntertwiner σ B C.1 Ξ A)` for
  irreducible admissible `Ξ` on `M_C` with `A : Ξ ≅ Ξ ∘ σ` and admissible
  induction.
- `leviInducedPiece σ B μ C : Submodule ℂ U` is the preimage of the span of
  these generators under the inclusion of `U`; every generator lies in `U`, so
  it is that span viewed inside `U`.
- `leviInducedFiltration σ B μ k : Submodule ℂ U` is the supremum of the
  pieces `leviInducedPiece σ B μ C` over the `C` with `k ≤ C.1.length`. It
  decreases in `k`, and level `k` is spanned by the twisted characters
  induced from refinements with at least `k` blocks.

The theorem `leviInducedFiltration_zero` proves
`leviInducedFiltration σ B μ 0 = ⊤`. Its proof maps both sides into
`Distribution (M_B)` by the injective inclusion of `U`. Each span of
`leviInducedTracesFrom` lies in `U`, so the image of its piece is that span
(`Submodule.map_comap_eq_of_le`). The supremum of these spans contains every
generator of `U`, hence equals `U`.

## Statement

`HasLeviJacquetMackeyRelations σ B μ CT L` asserts that there are
`T : ProperRefinement E B → Module.End ℂ U` and
`a : ProperRefinement E B → ProperRefinement E B → ℂ` such that

1. `T C x = x ∘ₗ (L C ∘ₗ CT C)` as distributions, for every `C` and every
   `x ∈ U`; in particular `x ↦ x ∘ₗ (L C ∘ₗ CT C)` maps `U` into `U`;
2. `a C C ≠ 0` for every `C`;
3. for all `C`, `D` and every `x` in `leviInducedPiece σ B μ D`,
   `T C x - a C D • x ∈ leviInducedFiltration σ B μ (D.1.length + 1)`;
4. for all `C`, `D`, the product `T C * T D` in `Module.End ℂ U`, which applies
   `T D` first, lies in `Submodule.span ℂ (Set.range T)`.

`TwistedLeviJacquetMackeyStatement` asserts
`HasLeviJacquetMackeyRelations σ B (μs B) CT L` for every `B` and all such
families `CT`, `L`, with carriers in `Type z'`. Condition 1 determines `T`,
since the inclusion of `U` is injective.

## Meaning of the operators

Let `x` be the twisted character of an admissible finite-length σ-pair
`(ρ, A)` of `M_B`. By the property of `L C`, `x ∘ₗ L C` is the twisted
character of `(r_C ρ, A_N)`, where `r_C ρ = relJacquet C.2.1 ρ` is admissible
of finite length. By the property of `CT C`, applied to this pair, composing
further with `CT C` gives the twisted character of the unnormalized induction
of `r_C ρ` to `M_B`. So `x ↦ x ∘ₗ (L C ∘ₗ CT C)` is the operator
`T_C = i_{M_B, M_C} ∘ r_{M_C, M_B}` of Rogawski, §8, on twisted characters
(see Normalization below).

The generators of `U` are of this form. The induction of an irreducible
admissible `Ξ` has finite length, and its carrier, a space of functions
`M_B → X`, lies in `Type (max v' z')`. An admissible representation of `M_B`
of finite length is the union of its fixed vectors under a countable basis of
compact open subgroups, each finite dimensional, so it has countable dimension
and is isomorphic to a representation on a carrier in `Type z'`. This is how
the hypotheses on `L C`, which quantify over carriers in `Type z'`, apply to
the generators of `U`.

## Comparison with the sources

**Group and automorphism.** Rogawski (1988) treats a connected reductive group
`G` over a `p`-adic field of characteristic `0` with an automorphism `ε` of
finite order fixing a minimal parabolic. Here `G` is the restriction of
scalars from `E` to `F` of `∏ᵢ GL_{Bᵢ}`, whose `F`-points form `M_B`, and `ε`
is the entrywise action of `σ`. The Weyl group `W = ∏ᵢ S_{Bᵢ}` has the
permutation matrices as representatives, and these have entries `0` and `1`,
so `ε` fixes them and acts trivially on `W`. Every standard Levi subgroup of
`M_B` is the Levi product of a refinement of `B`, and is `ε`-stable.

**Lemma 8.2(a) and the scalars.** Rogawski, Lemma 8.1 (printed p. 222),
gives `r_{NG} ∘ i_{GM}(ρ) = ∑_w i_{N,N(w)} ∘ w ∘ r_{M(w),M}(ρ)` modulo
`R(N*)°`, over the `ε`-fixed minimal-length representatives
`w ∈ W(N, M)` of `W_N\W/W_M`, with `M(w) = M ∩ w⁻¹Nw` and
`N(w) = N ∩ wMw⁻¹`. Lemma 8.2(a) (printed p. 222) deduces
`T_N ∘ i_{GM}(ρ) = ∑_w i_{G,M(w)} ∘ r_{M(w),M}(ρ)` modulo `R(G*)°`. The
subgroup `R(G*)°` is generated by the irreducible `G*`-modules whose
restriction to `G` is a direct sum of `t > 1` inequivalent `ε`-conjugates
(§2, printed p. 217), and twisted traces vanish on it (§5, printed p. 218).
Rogawski's `G*`-modules have `π(ε)^l = 1`, while the intertwiners here are
arbitrary. For an irreducible pair `(Ξ, A)`, `A^l` commutes with `Ξ` and is a
nonzero scalar by Schur's lemma, so a rescaling of `A` gives a `G*`-module;
the induced and Jacquet intertwiners and the twisted characters scale by the
same factor. Take `N = M_C` and `M = M_D`, and `x` the twisted character of
`i_{GM}(Ξ)` for an irreducible σ-pair `Ξ` of `M_D`. Here every `w` is
`ε`-fixed, and `M(w)` is the Levi product of a refinement `D_w` of `D`, so
`D_w` has at least as many blocks as `D` and is a proper refinement of `B`.

- If `D_w ≠ D`, then `D_w` has more blocks than `D`. The term is the twisted
  character of the induction from `M_{D_w}` of a finite-length σ-pair, which
  is a combination of twisted characters of inductions of irreducible
  σ-pairs of `M_{D_w}`: along a composition series stable under the
  intertwiner, the irreducible pieces contribute their twisted characters and
  the pieces whose irreducible constituents are permuted nontrivially
  contribute zero (Rogawski, Lemma 2.1 and Corollary 2.3, printed p. 217).
  So the term lies in `leviInducedFiltration σ B μ (D.1.length + 1)`.
- If `D_w = D`, that is `w M_D w⁻¹ ⊆ M_C`, the term is `x` itself.

Hence condition 3 holds with
`a C D = #{w ∈ W(M_C, M_D) : w M_D w⁻¹ ⊆ M_C}`, which depends only on `C` and
`D`, and extends to the span of the generators by linearity. For `C = D` the
identity `w = 1` is counted, so `a C C ≥ 1`. For `D` with as many blocks as
`C`, `a C D` is `P(M_C) = #{w : w M_C w⁻¹ = M_C}` when `M_D` is conjugate to
`M_C` and `0` otherwise; this is Rogawski's formula in §9 (printed p. 223) for
the action of `T_N` on `R^d / R^{d+1}`, `d = d(N)`. The same expansion shows
that `T C` maps the generators of `U`, hence `U`, into `U`.

**Lemma 8.2(b).** Rogawski, Lemma 8.2(b) (printed pp. 222–223), gives
`T_N ∘ T_M(π) = ∑_w T_{M(w)}(π)` modulo `R(G*)°`, over the same `w`. With
`N = M_C` and `M = M_D`, each `M(w)` is the Levi product of a proper
refinement `D_w` of `B`, so `T C * T D = ∑_w T (D_w)` on `U`. This gives
condition 4. In §9 these relations produce the operator
`A = P(1 - ∑ c_M T_M)` that underlies the descent identity
`TwistedLeviJacquetDescentStatement`.

**Normalization.** Rogawski's `i` and `r` are normalized (§3, printed
p. 218). Let `δ` be the modulus character of `relParabolic E B C` restricted
to `M_C`. Unnormalized induction of `τ` is normalized induction of
`τ ⊗ δ^{-1/2}`, and the unnormalized Jacquet module of `ρ` is the normalized
one tensored with `δ^{1/2}`. So the composite `Ind ∘ relJacquet` is the
normalized composite `T_C`. The modulus character is invariant under `σ`, so
the intertwiners are unchanged, and `U` and its pieces are the same for
normalized induction: `Ξ ↦ Ξ ⊗ δ^{-1/2}` permutes the irreducible σ-pairs of
`M_C`.

**Trivial extension.** For `σ = 1` the automorphism is inner and Rogawski does
not apply. Then the relations are those of Bernstein–Deligne–Kazhdan (1986),
Corollary 5.4 (i) and (ii) (printed p. 190), deduced from Lemma 5.4
(printed p. 189), and the scalars are those of §5.5 (printed
p. 190), with `P(N) = #(Norm(N, W)/W_N)`. The intertwiner commutes with the
representation and is a scalar on irreducible pieces.

**Rank zero and minimal shapes.** If `B` has no proper refinement, for
example when `n = 0` or when every block of `B` has size `1`, then
`ProperRefinement E B` is empty, `U` is the span of the empty set, and the
relations hold with the empty families.

These comparisons explain the formulation; they are not Lean results here.

## Sources

- J. D. Rogawski, *Trace Paley–Wiener theorem in the twisted case*, Trans.
  Amer. Math. Soc. 309 (1988), 215–229. Literature ID
  `rogawski-1988-twisted-trace-paley-wiener`, SHA-256
  `86fbe930fc1db80a3a0f279db5d83af85b7e37dc7e041d813ebc9f5fdcb7c274`.
  §2 and Lemma 2.1, Corollary 2.3 (p. 217); §3 (p. 218); Lemmas 8.1 and 8.2
  (pp. 221–223); §9 (p. 223). PDF page = printed page − 214.
- J. Bernstein, P. Deligne and D. Kazhdan, *Trace Paley–Wiener theorem for
  reductive p-adic groups*, J. Analyse Math. 47 (1986), 180–192. Literature ID
  `bernstein-deligne-kazhdan-1986-trace-paley-wiener`, SHA-256
  `2f422d01982c19c65541cb15297694b573ec517220fe7ecd3c0ec180c8c1e472`.
  Lemma 5.4 (p. 189), its Corollary and §5.5 (p. 190). PDF page = printed
  page − 179.
