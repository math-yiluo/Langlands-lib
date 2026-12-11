# Twisted traces through an Iwahori compression

The module `Langlands.Representation.Jacquet.TwistedIwahoriContractionTrace`
proves `Langlands.Jacquet.trace_compressedAction_mul_twist_of_iwahoriContraction`.
This theorem computes the trace of a compression twisted by an automorphism on the
fixed vectors of a compact open subgroup. The answer is a trace on the
corresponding fixed space of the Jacquet coinvariants. It extends
`Langlands.Jacquet.trace_compressedAction_mul_of_iwahoriContraction` of the module
`Langlands.Representation.Jacquet.IwahoriContractionTrace` to a twisting operator
that need not commute with the compression. The module also proves a
linear-algebra lemma and three supporting results.

## Statements

**Linear algebra.** `trace_eq_of_surjective_of_pow_eq_zero_on_ker`: let `W` be a
finite-dimensional vector space over a field, and `π : W → U` a surjective linear
map. Let `T` and `Z` be endomorphisms of `W` and `U` with `π (T x) = Z (π x)` for
all `x`. If `T ^ k` vanishes on `ker π` for some `k`, then
`trace_W T = trace_U Z`.

**Automorphisms.**

- `mulAut_pow_mem_iff`: if an automorphism `σ` satisfies `σ x ∈ H ↔ x ∈ H` for
  a subgroup `H`, then so does every power `σ ^ k`.
- `IsWeakIwahoriContraction.map_mulAut`: an automorphism `τ` that preserves
  `K`, `N`, `M` and `Nbar` in this sense sends an element satisfying
  `IsWeakIwahoriContraction K N M Nbar g` to one satisfying
  `IsWeakIwahoriContraction K N M Nbar (τ g)`.

**Twisting operators.** Let `ρ` be a smooth complex representation of `G` on `V`,
`K` a compact open subgroup, and `σ` an automorphism of `G` with
`σ x ∈ K ↔ x ∈ K`. Let `A` be an endomorphism of `V` with
`A (ρ x v) = ρ (σ x) (A v)`.

- `twist_mem_fixedVectors`: `A` maps `V^K` into itself.
- `averageMap_twist`: `A` commutes with the average `e_K` over `K`.

**Main theorem.** Let `N`, `M` and `Nbar` be subgroups with `M` normalizing `N`.
Suppose `g` satisfies `Jacquet.IsIwahoriContraction K N M Nbar g`, that `g`
commutes with every element of `M`, and that `V^K` is finite dimensional. Let `σ`
preserve `K`, `N`, `M` and `Nbar` (each in the form `σ x ∈ H ↔ x ∈ H`). Let `A`
be an endomorphism of `V` with `A (ρ x v) = ρ (σ x) (A v)` and `A ^ l = 1` for
some `l > 0`. Write `C = Jacquet.compressedAction ρ hρ K hK g`, the endomorphism
`v ↦ e_K(ρ(g)v)` of `V^K`, and `A'` for the restriction of `A` to `V^K`. Write
`p = Jacquet.fixedJacquetMap ρ N M hMN K` for the quotient map
`V^K → (V_N)^{K ∩ M}`. Let `Z` be an endomorphism of `(V_N)^{K ∩ M}` with
`p (C (A' x)) = Z (p x)` for all `x` in `V^K`. Then

`trace_{V^K}(C A') = trace_{(V_N)^{K ∩ M}}(Z)`.

The automorphism `σ` need not fix `g`, so `A'` need not commute with `C`. In
that case `trace_compressedAction_mul_of_iwahoriContraction` does not apply. The
automorphism `σ` itself is not assumed to have finite order. The group and
carrier universes are independent.

## Proofs

**Linear algebra.** Let `P = ker π`. It is `T`-stable. Choose a complement `S`
(`Submodule.exists_isCompl`) and let `q` be the projection onto `S` along `P`.
Then `T = T₁ + T₂` with `T₂ = (1 - q) T q`. The operator `T₂` maps `W` into `P`
and kills `P`, so `T₂ ^ 2 = 0` and its trace vanishes
(`LinearMap.isNilpotent_trace_of_isNilpotent`). The operator `T₁` preserves
both `P` and `S`. Mathlib's `LinearMap.trace_eq_sum_trace_restrict` splits its
trace over the internal direct sum `P ⊕ S`. On `P`, `T₁` agrees with `T`, so
its `k`-th power vanishes there and its trace is zero. On `S`, `T₁` acts as
`q T`. The restriction of `π` to `S` is a linear equivalence onto `U`, and it
conjugates `T₁` to `Z`. `LinearMap.trace_conj'` gives the equality.

**Automorphisms.** `mulAut_pow_mem_iff` is an induction on `k`. For
`map_mulAut`, conjugation by `τ g` on `K ∩ N` is `τ` applied to conjugation by
`g` on `τ⁻¹(K ∩ N) = K ∩ N`, and the same holds for `K ∩ M` and `K ∩ Nbar`.

**Twisting operators.** For `w ∈ V^K` and `k ∈ K`, the element `σ⁻¹ k` lies in
`K`, so `ρ k (A w) = A (ρ (σ⁻¹ k) w) = A w`. For the average, `e_K (A v)` is
`K`-fixed, so it equals `e_K` of itself. The published
`Jacquet.map_averageMap_of_forall_eq` and `Jacquet.averageMap_apply_of_mem` then
identify it with `A (e_K v)`.

**Main theorem.**

1. From `averageMap_twist`, `A' C_x = C_{σ x} A'`, where `C_x` denotes the
   compression by `x`. By induction, `A'^k C_x = C_{σ^k x} A'^k`.
2. Each `σ^i g` satisfies `IsWeakIwahoriContraction K N M Nbar`, by
   `IsIwahoriContraction.isWeakIwahoriContraction` and `map_mulAut`. It lies in
   `M`, so it commutes with `g`. The published
   `Jacquet.compressedAction_mul_of_factor` writes `C_g C_{σ^i g}` and
   `C_{σ^i g} C_g` as the compressions of `g σ^i g = σ^i g g`. Hence `C_g`
   commutes with every `C_{σ^i g}`.
3. By induction, `(C_g A')^(k+1) = C_g Q_k A'^(k+1)` with
   `Q_k = C_{σ g} ⋯ C_{σ^k g}`, which commutes with `C_g`. Since `A'^l = 1`,
   `(C_g A')^l = C_g Q` with `Q` commuting with `C_g`, and so
   `(C_g A')^(l n) = C_g^n Q^n`.
4. Mathlib's `LinearMap.eventually_iSup_ker_pow_eq` gives `n` with
   `ker C_g^n` equal to the power-kernel supremum
   `Jacquet.powerKernelSup ρ hρ K hK g`. The published
   `Jacquet.powerKernelSup_eq_ker_of_iwahoriContraction` identifies that
   supremum with `ker p`. So `(C_g A')^(l n)` vanishes on `ker p`.
5. `p` is surjective by the published
   `Jacquet.fixedJacquetMap_surjective_of_iwahoriContraction`. The
   linear-algebra lemma, with `T = C_g A'` and exponent `l n`, gives the trace
   identity.

## Provenance

This is derived from the stable-image form of Jacquet's lemma in the module
`Langlands.Representation.Jacquet.IwahoriContractionAdmissibility`, which follows
David Renard, *Représentations des groupes réductifs p-adiques*, VI.6.1. It
serves the twisted elementary trace in
`Langlands.Representation.Jacquet.ElementaryTraceProof`. That trace is the
twisted analogue of Proposition 4 stated on p. 523 of J.-P. Labesse,
*Fonctions élémentaires et lemme fondamental pour le changement de base stable*,
Duke Math. J. 61 (1990). Labesse obtains it from integrability of twisted
characters and a twisted form of Casselman's theorem. The compression argument
here is a different route to the same trace identity.
