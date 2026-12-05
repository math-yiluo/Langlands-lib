# Proof of the wall relation of Lapid's main-term inner products

Module `Langlands.Global.WavePacketMainTermWallProof` proves
`Langlands.Global.WavePacketMainTermWallStatement`
([statement](LocalWavePacketMainTermWallStatement.md), module
`Langlands.Global.LocalWavePacketMainTermWallStatement`) as the theorem
`Langlands.Global.wavePacketMainTermWall`, with no hypotheses and no universe parameters.

## The statement

The proposition has the binders and hypotheses of `WavePacketMainTermFamilyStatement` and the
first clause of its conclusion. With

`F^{e,β}_{S,t,t'}(λ, λ') = ∑_{a, a'} coeffS_{S,t,j,a}(λ) · conj(coeffS'_{S,t',j',a'}(λ')) ·
(ψS_{S,t,j,a}, ψS'_{S,t',j',a'})_S`

the inner products of the expansions of `M(t, λ)φ_j(λ)` and `M(t', λ')φ'_{j'}(λ')` in square
integrable forms on `P_S` (the Lean `let` `innerS`), it says: if `(ws, cs)` presents
`s ∈ Ω(S, S₂)` fixing pointwise the hyperplane `⟨μ, α^∨⟩ = 0` of `𝔞_S^*` for a simple root
`α ∉ S`, if `t₂ = s t` and `t₂' = s t'` on parameters, and if `λ = i x ∈ DMS`, `λ' = i x' ∈ DMS'`
satisfy `⟨tλ + t'λ̄', α^∨⟩ = 0`, then `F^{e,β}_{S,t,t'}(λ, λ') = F^{s e,β}_{S₂,t₂,t₂'}(λ, λ')`
for all coordinates `e` of `𝔞_S^*` and all continuous compactly supported weights `β` with
`∫ β = 1`. The Markdown page of the statement module gives the exact data.

## The proof

The proof is the single term

```lean
wavePacketMainTermWallReduction MainTermFamily.intertwiningSquareIntegrableExpansion
  intertwiningCocycle MainTermFamily.intertwiningImaginaryUnitarity
  standardIntertwiningWallShift
```

It applies the reduction theorem `wavePacketMainTermWallReduction`
([reduction](LocalWavePacketMainTermWallReduction.md), module
`Langlands.Global.LocalWavePacketMainTermWallReduction`). That theorem proves
`WavePacketMainTermWallReductionStatement`, the implication

`IntertwiningSquareIntegrableExpansionStatement → IntertwiningCocycleStatement.{0} →
IntertwiningImaginaryUnitarityStatement → StandardIntertwiningWallShiftStatement →
WavePacketMainTermWallStatement`.

The four premises are Library theorems with no hypotheses.

1. `Langlands.Global.MainTermFamily.intertwiningSquareIntegrableExpansion`
   (module `Langlands.Global.LocalWavePacketMainTermFamilyProof`,
   [page](LocalWavePacketMainTermFamilyProof.md)) proves
   `IntertwiningSquareIntegrableExpansionStatement`: for `φ ∈ A^2_P`, a finite expansion
   `M(w, λ)φ = ∑ i, coeff i λ * ψ i` with `ψ i ∈ A^2_Q`, valid for sufficiently regular `λ`,
   whose coefficients are meromorphic on one domain containing the imaginary axis. This is the
   Library's finite-expansion form of two facts in Lapid 2011, §2, p.312: the meromorphic
   continuation of `M(w, λ)φ` with values in a finite-dimensional subspace of `A^2_Q`, which is
   part of his working hypothesis, and the holomorphy on the imaginary axis, which he deduces
   right after it.
2. `Langlands.Global.intertwiningCocycle` (module
   `Langlands.Global.AdelicIntertwiningCocycleProof`,
   [page](AdelicIntertwiningCocycleProof.md)) proves `IntertwiningCocycleStatement.{u}` in every
   universe `u`. Here Lean instantiates it at `u = 0`, which gives the cocycle relation
   `M(w'w, λ) = M(w', wλ) M(w, λ)` of the continued operators (Bernstein–Lapid 2024,
   Theorem 2.3 (5); it is also among the functional equations of Lapid's working hypothesis).
3. `Langlands.Global.MainTermFamily.intertwiningImaginaryUnitarity` (module
   `Langlands.Global.LocalWavePacketMainTermFamilyProof`) proves
   `IntertwiningImaginaryUnitarityStatement`: on the imaginary axis, the continued `M(w, λ)` is
   holomorphic and preserves the inner products of finite families of square-integrable forms,
   with coordinates transported by `w` (Mœglin–Waldspurger IV.1.11 (b) and its proof IV.3.12;
   Lapid 2011, §2, p.312).
4. `Langlands.Global.standardIntertwiningWallShift` (module
   `Langlands.Global.AdelicStandardIntertwiningWallShiftProof`,
   [page](AdelicStandardIntertwiningWallShiftProof.md)) proves
   `StandardIntertwiningWallShiftStatement`: if `s ∈ Ω(S, S₂)` fixes pointwise the hyperplane
   `⟨μ, α^∨⟩ = 0` of `𝔞_S^*` for a simple root `α ∉ S`, then `M(s, μ + δ)φ = M(s, μ)φ` whenever
   `⟨δ, α^∨⟩ = 0` (the rank-one case of Arthur 1982, §1, (1.3), p.1293).

Inside the reduction, these inputs carry out Arthur's argument for the compatibility on a common
wall. The expansion input expands each `M(t, λ) v_l`, each `M(t', λ') v'_l` and `M(s, ·)` on the
resulting finite family of square-integrable forms. The cocycle relation factors
`M(t₂, λ) = M(s, tλ) M(t, λ)` and `M(t₂', λ') = M(s, t'λ') M(t', λ')`. Write `tλ = i y` and
`t'λ' = i y'`; the hypothesis `⟨tλ + t'λ̄', α^∨⟩ = 0` says that `δ = i (y' − y)` satisfies
`⟨δ, α^∨⟩ = 0`, so the wall shift moves the parameter of the second factor from `i y'` to `i y`.
Unitarity of `M(s, ·)` at `i y` then carries the inner products on `P_S` (coordinates `e`) to
those on `P_{S₂}` (coordinates `s e`). The page of the reduction module describes these steps
and the lemmas that implement them.

The checked axioms of `wavePacketMainTermWall` are `propext`, `Classical.choice` and
`Quot.sound`.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (PDF page = printed page + 9).
  §8, p.328: the main terms are grouped into `(G, M)`-families following Arthur 1982, §§1–2.
  §2, p.312: the working hypothesis, and the remark that for imaginary `λ` the operator
  `M(w, λ)` is unitary, hence holomorphic.
- J. Arthur, *On a family of distributions obtained from Eisenstein series II: Explicit
  formulas*, Amer. J. Math. 104 (1982), registered as `arthur-1982-eisenstein-distributions-II`.
  §1, p.1293: formula (1.3), `M(s, λ)` depends only on the projection of `λ` to `(𝔞_M^L)^*`
  when `s` fixes `𝔞_L`. §2, pp.1298–1299: the compatibility on common walls of adjacent
  chambers.
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*,
  J. Amer. Math. Soc. 37 (2024), registered as
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein`, Theorem 2.3 (5), p.191: the
  cocycle relation.
- C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series* (1995),
  registered as `moeglin-waldspurger-1995-spectral-decomposition`. IV.1.11 (b), p.141:
  `M(w, ·)` is holomorphic at every `λ` with `Re λ = 0`. Its proof, IV.3.12, p.161, uses
  `(M(w, λ)φ, M(w, λ)φ) = (φ, φ)` for imaginary `λ`, from the adjunction formula and the
  functional equation.
