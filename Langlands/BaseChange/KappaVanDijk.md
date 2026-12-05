# The `κ`-twisted van Dijk formula

Module `Langlands.BaseChange.KappaVanDijk`. `Langlands.BaseChange.kappaVanDijk` proves
`KappaVanDijkStatement.{u, uV}` (module `Langlands.BaseChange.KappaVanDijkStatement`), with both
universe parameters free: the identity of distributions behind formula (*) of
Henniart–Lemaire, *Formules de caractères pour l'induction automorphe*, J. reine angew. Math.
645 (2010), 3.7 (printed pp. 58–59), which they take from Henniart–Herb (1995), §4.6, Lemma 2.

For a nonarchimedean local field `F`, a continuous character `κ : Fˣ → Circle`, a block shape
`B` of `n`, admissible representations `π i` of the blocks `GL_{n_i}(F)` on spaces `V i`,
nonzero `ℂ`-linear operators `A i : V i → V i` with `π_i(g) A_i = κ(det g) A_i π_i(g)` for every
`g` (the two conditions of `IsKappaIntertwiner κ (π i) (A i)`), Haar measures `μG`, `μM`, `μU`
giving volume one to `K = GL_n(𝒪_F)`, `M(𝒪_F)` and `U ∩ K`, the Haar probability `μK` on `K`, a
test function `φ` on `G = GL_n(F)` and a test function `ψ` on `M` with
`ψ(x) = δ_P(x)^{1/2} ∫_U ∫_K φ(k⁻¹ x u k) κ(det k) dk du`, it gives

`twistedDistribution μG i(π) A φ = twistedDistribution μM ρ A_M ψ`,

where `i(π) = (LocalFieldData.ofInstances F).normalizedProductInduced B π`,
`A = inducedKappaIntertwiner B κ hκ π A hA`, `ρ = B.blockTensor π` and
`A_M = leviTensorOperator B A`. The twisted distributions are the finite-rank traces
`trace(i(π)(φ) ∘ A)` and `trace(ρ(ψ) ∘ A_M)` (`twistedDistribution_apply`). No irreducibility
is assumed. The proof uses only the intertwining equation of the `A i`; their nonvanishing is
part of the hypothesis `hA` with which `inducedKappaIntertwiner` and the statement are formed.

The proof is the classical computation of van Dijk's formula, as in the Library's proof of the
σ-twisted formula `TwistedVanDijkStatement` (`Langlands.BaseChange.TwistedVanDijk.Proof`), with
the twist by `κ ∘ det` instead of an automorphism: it is the computation carried out in the
section "Relation to the source" of the statement's Markdown. The kernel computation is in
`Langlands.BaseChange.KappaVanDijk.Kernel`, whose notation (levels `L`, cosets `K/K'`,
representatives `rep x`, mass `c = μK(K')`, kernels `Φ_{g,y}`) is used below.

## Proof of `KappaVanDijk.twistedDistribution_inducedKappaIntertwiner`

This theorem is the formula for given measures; `kappaVanDijk` equips `GL_n(F)` and `M` with
their Borel σ-algebras and applies it.

1. `exists_kappaLevel` gives a level `L` of `φ`, a compact open subgroup `K' ≤ K` under which
   `φ` is invariant on both sides and on which `κ ∘ det` is trivial. The space `W'` of
   `K'`-fixed vectors of `i(π)` is finite-dimensional (`isAdmissible_normalizedProductInduced`),
   and the range of `i(π)(φ) ∘ A` lies in it, since `φ` is left invariant under `K'`
   (`Hecke.integratedAction_range_le_fixedVectors`). So the trace is the trace of the
   restriction to `W'` (`FiniteRankEnd.trace_eq_subspace`).
2. On `W'`, the operator factors as `S ∘ R`, where `R : W' → (K/K' → ⊗ V_i)` evaluates at the
   coset representatives, `ξ ↦ (x ↦ ξ(rep x))`, and `S` is `kappaCompactOperator` with values in
   `W'` (`kappaCompactOperator_mem_fixedVectors`). This is the kernel formula
   `eval_integratedAction_inducedKappaIntertwiner`.
3. `trace(S ∘ R) = trace(R ∘ S)` (`FiniteRankEnd.trace_ofFactorization`), and `R ∘ S` is the
   block operator on `K/K' → ⊗ V_i` (`FiniteRankEnd.blockOperator`) with entries
   `c ρ(Φ_{rep x, rep y}) ∘ A_M` (`kappaKernelOperator`); each entry has finite rank because
   `ρ(·)` of a test function has finite rank (`Character.finiteRankIntegratedAction`).
4. `FiniteRankEnd.trace_blockOperator`: the trace is the sum of the traces of the diagonal
   entries, which by linearity is the trace of `ρ(∑_x c Φ_{rep x, rep x}) ∘ A_M`.
5. `sum_kappaKernelTest_diag` and the hypothesis on `ψ` give `∑_x c Φ_{rep x, rep x} = ψ`, so the
   trace is `trace(ρ(ψ) ∘ A_M)`, the Levi twisted distribution.

Since the operator `A_M` stands to the right of `ρ(Φ)` in the kernel operator, the diagonal sum
is `ψ` itself; unlike the σ-twisted proof, no transport of `ρ(ψ ∘ σ)` along the intertwiner is
needed. The Haar normalizations enter only through `iwasawa_measure_eq` in the kernel formula.
