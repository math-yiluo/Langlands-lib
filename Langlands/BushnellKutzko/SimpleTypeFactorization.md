# Factorization of the intertwining double cosets of a simple type of kind (a) in `B_β^×`

The module `Langlands.BushnellKutzko.SimpleTypeFactorization` proves
`simpleTypeData_exists_factorization`. This is the factorization of
`PositiveDepthTypeHeckeFactorizationStatement`, stated in `Aut_F(V)` for a pair exhibited by
data of kind (a).

## Mathematical context

In BK93 (Bushnell–Kutzko, *The admissible dual of GL(N) via compact open subgroups*, 1993),
(5.5.11) (printed p. 185) puts every intertwining element of a simple type `(J, λ)` in
`J w J` for some `w ∈ W̃(𝔅)`, and Lemma (5.6.11) (printed pp. 191–193) shows that for a
reduced word `w = w' s` the convolution `Ψ[w'] * Ψ[s]` of the corresponding Hecke operators is
supported on `J w J`. BK93 computes that support in the Hecke algebra of the auxiliary
representation `λ'` of `U(𝔅) J¹_M` of (5.5.12)–(5.5.13), with (1.6.1) and with the pointwise
equality `U(𝔅) w' U(𝔅) s U(𝔅) = U(𝔅) w U(𝔅)` of (5.6.12)–(5.6.13). The theorem here is a
group-theoretic statement of the same kind, which the source does not state as such:
`J x J s J ∩ I_G(ρ) ⊆ J x s J` along an ascending word. It is proved by a different route:
it applies the abstract theorem `BlockCoordinates.exists_factorization` (module
`Langlands.BushnellKutzko.BlockCoordinateFactorization`) to block coordinates built from lifts
of the layer bases of the simple type.

## Statement

`simpleTypeData_exists_factorization`: let `F` be a nonarchimedean local field, `V` an
`F`-vector space, `J ≤ Aut_F(V)` and `ρ` a complex representation of `J` with
`IsSimpleTypeData ψF S q e ρ`. Let `y ∈ B_β^× = centralizerUnitGroup S.b` intertwine `ρ`
(`y ∈ representationSelfIntertwining ρ`). Then there are `p ∈ Aut_F(V)` and a list
`l = [s₁, …, s_k]` such that

- `p ∈ B_β^×`, `p` normalizes `J` and `p` intertwines `ρ`;
- every `s ∈ l` lies in `B_β^×`, satisfies `s * s = 1`, intertwines `ρ`, and every element of
  `J s J s J` that intertwines `ρ` lies in `J` or in `J s J`;
- `y ∈ J (p s₁ ⋯ s_k) J`;
- for `j < k`, every element of `J (p s₁ ⋯ s_j) J s_{j+1} J` that intertwines `ρ` lies in
  `J (p s₁ ⋯ s_{j+1}) J`.

## Proof

`simpleTypeData_intertwining` (module `SimpleTypeDataIntertwining`) unpacks the hypothesis:
`S` is simple, `e` is the `𝔬_E`-period of the chain, and there are an irreducible cuspidal
`σ₀` of `GL_f(k_E)`, layer bases `b i` and the layer reduction `φ` on `U = U(𝔅_β)`. With
`τ = σ₀^{⊗e} ∘ φ`, it gives the facts A2–A5, which are items 2–5 on the page of
`SimpleTypeDataIntertwining`: (A2) an element of `B_β^×` intertwines `ρ` if and only if it
intertwines `τ`; (A3) `I_G(ρ) ⊆ J (B_β^× ∩ I_G(ρ)) J`; (A4) `J ⊆ U · U¹(𝔄)`; (A5) `U ≤ J`,
and the normalizer `𝔎(𝔅_β)` of the chain in `B_β^×` normalizes `J`.

Write `E = F[β]` (a field), and choose a uniformizer `ϖ` of `𝔬_E` and lifts `v i k ∈ L_i` of
the layer basis vectors `b i k` (`intervalMk_surjective`).
`RelativeSplitting.exists_blockCoordinates` gives block coordinates `X` of the chain with
`X.basis (i, k) = v i k` and `X.ϖ = ϖ`. Then `BlockCoordinates.exists_factorization` is
applied with `D = B_β^×`, `U = U(𝔅_β) = relativeUnitFiltration S.chain S.b 0`, the group `J`
and `I = I_G(ρ)`. Its hypotheses are checked as follows.

- `U = D ∩ U(𝔄)`: the definition of `relativeUnitFiltration`.
- The monomial elements `X.monF u` are `E`-linear, so they lie in `B_β^×`
  (`centralizerUnitsRestrictScalars_range`).
- Block-diagonal parts (`hdiag`): the idempotents `ε_t` are `E`-linear, so they commute with
  `β`. For `c ∈ B_β^×` the block-diagonal part `∑_{t=0}^{e−1} ε_t c ε_t` therefore commutes
  with `β`, and so does every unit `μ` with this underlying endomorphism; hence `μ ∈ B_β^×`.
- `hcoset`: the Library theorem `relativeUnitDoubleCoset` (BK93 (1.6.1)) at level `1` gives
  `U¹(𝔄) w U¹(𝔄) ∩ B_β^× = U¹(𝔅_β) w U¹(𝔅_β)` for `w ∈ B_β^×`, and `U¹(𝔅_β) ≤ U(𝔅_β)`.
- Monomial elements intertwine `ρ`: `centralizerMonomial_mem_selfIntertwining` (module
  `CentralizerMonomialIntertwining`) shows that an element `w ∈ B_β^×` with
  `w (v i k) = ϖ^{a i} v (θ i) k`, for a permutation `θ` of `Fin e` and integers `a i`,
  intertwines `τ`. For `X.monF u` it applies with the residue permutation `θ = resPerm u` and
  the translation parts `a i = ⌊u(i) / e⌋` (`X.monLin_basis`); then A2.
- `hNF`: `centralizerIntertwiningNormalForm` (module
  `CentralizerIntertwiningNormalFormProof`) puts every `c ∈ B_β^×` intertwining `ρ`, hence
  `τ` (A2), in `U w U` for some `w ∈ B_β^×` with `w (v i k) = ϖ^{a i} v (θ i) k`, for a
  permutation `θ` of `Fin e` and integers `a i`. By `eq_monLin_ofPerm`,
  `w = X.monF (ofPerm θ a)`.
- `hI`, `hJ`, `U ≤ J`: A3, A4 and the first part of A5.
- The monomial elements of the translations lie in `B_β^×` and stabilize the chain
  (`monF_shift_mem_stabilizer`), so they lie in `𝔎(𝔅_β)` and normalize `J` (second part of A5).

The representation space `Fin d → ℂ` of `σ₀` is nonzero because `σ₀` is irreducible; this is
needed by `centralizerMonomial_mem_selfIntertwining`.
