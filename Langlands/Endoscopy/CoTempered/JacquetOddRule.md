# Theorem C.4.4 (1) for a Jacquet spectrum

Module `Langlands.Endoscopy.CoTempered.JacquetOddRule`.

Source: Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv:2410.13504), Appendix C, Theorem C.4.4 (1) and its proof
(pp. 175–176), with Theorem C.4.3 (p. 174).

Theorem C.4.4 (1) says: let `φ` be tempered, containing `ρ ⊠ S_{2x+1}` with odd multiplicity
`k`, and let `π ∈ Π_φ` with `D^{(k)}_{ρ|·|^x}(π) = 0`. Then `π₁ = D^{(k-1)}_{ρ|·|^x}(π)` is
nonzero, tempered, and lies in `Π_{φ₁}` with
`φ₁ = φ - (ρ ⊠ S_{2x+1})^{⊕ k-1} ⊕ (ρ ⊠ S_{2x-1})^{⊕ k-1}`, and its character is that of `π`
under the canonical isomorphism of component groups. Its proof writes `k = 2l + 1`, takes
`π' ∈ Π_{φ'}` with `φ' = φ - (ρ ⊠ S_{2x+1})^{⊕ 2l}` and the restricted character, so that
`π = Δ([-x, x]_ρ)^{× l} ⋊ π'` is irreducible, and computes by Tadić's formula
`D^{(k-1)}_{ρ|·|^x}(π) = Δ([-(x-1), x-1]_ρ)^{× l} ⋊ D^{(0)}(π') = Δ([-(x-1), x-1]_ρ)^{× l} ⋊ π'`.

The module states that this rule holds for the derivative system of a
`JacquetSpectrum` (module `JacquetSpectrum`) once the decomposition of the proof is realized.
The rule itself is `DerivativeSystem.OddRule` (module `JacquetTransport`).

## Setting

A `X : JacquetSpectrum W` has labels `X.Rep` with blocks `X.param σ` (a multiset of pairs
`(ρ, d)` for `ρ ⊠ S_d`) and character values `X.gen σ`, an embedding `X.code` of labels into
an ambient type `X.U`, and for each `(ρ, d)` with `d = 2x + 1` an operator `X.jac ρ d` on
`X.U →₀ ℕ` (the undivided Jacquet multiplicity operator for `ρ|·|^x`).
`X.power ρ d σ k` is `(X.jac ρ d)^k` applied to the label of `σ`, that is `k!` times the
semisimplified derivative `D^{(k)}_{ρ|·|^x}`. `X.system` is the `DerivativeSystem` whose
derivative at `(ρ, d)` extracts a single label from the power of order
`m = (X.param σ).count (ρ, d)`, and `X.prev ρ d σ` extracts a single label from the power of
order `m - 1` (`JacquetSpectrum.single`: the label `τ` with power equal to `(m-1)!` times the
label of `τ`, if one exists).

## `JacquetSpectrum.OddPrevious X σ ρ d`

With `m = (X.param σ).count (ρ, d)`, the fields are:

- `D : ECR.PreviousDerivative (X.jac ρ d) (X.code σ) m`: operators `D.A`, `D.L`, `D.R`, `D.B`
  on `X.U →₀ ℕ` satisfying the one-cuspidal projections of Tadić's formula
  (`ECR.PairDerivative`: `A` induces by the full segment `Δ([-x, x]_ρ)`, `L` and `R` by the
  two single deletions, `B` by the double deletion `Δ([-(x-1), x-1]_ρ)`), `D.B` injective on
  nonzero vectors, numbers `l`, `n` with `m = n + 2l + 1`, and a label `D.r` of `X.U` with
  `(D.A)^l (D.r) = X.code σ`, where `n = 0`, or `n = 1` and the first derivative of `D.r` is
  nonzero. This is `π = Δ([-x, x]_ρ)^{× l} ⋊ π'` with `π' = D.r`.
- `τ : X.Rep` and `lower : (D.B)^l (D.r) = X.code τ`: the induction
  `Δ([-(x-1), x-1]_ρ)^{× l} ⋊ π'` is the single label `τ`.
- `param : X.param τ = JacquetBlocks.residualB (X.param σ) ρ d m`: the blocks of `τ` are those
  of `σ` with `m - 1` copies of `(ρ, d)` replaced by `(ρ, d - 2)` (deleted when `d = 2`), that
  is `φ₁` of Theorem C.4.4 (1).
- `gen : ∀ c e, (c, e) ∈ X.param τ → X.gen τ c e = X.gen σ c e`: the character of `τ` agrees
  with that of `σ` on the blocks of `τ`.

The fields `lower`, `param` and `gen` are the packet identification of the induced
representation in the proof of Theorem C.4.4; the structure records them as data.

## `JacquetOddRuleStatement`

`JacquetOddRuleStatement.{w,v,a,i,o,r}` is the proposition: for every type `W` with decidable
equality and every `X : JacquetSpectrum W`, if

- for every label `σ` and every block `(ρ, d) ∈ X.param σ` with `2 ≤ d` there is a realized
  top derivative `X.Top σ ρ d` (module `JacquetSpectrum`), and
- for every label `σ` and every `(ρ, d)` with `2 ≤ d`, odd multiplicity
  `m = (X.param σ).count (ρ, d)` and `X.power ρ d σ m = 0` there is an
  `X.OddPrevious σ ρ d`,

then `X.system.OddRule X.prev`: for every `σ` and `(ρ, d)` with `2 ≤ d`, positive odd
multiplicity `m` and `X.system.deriv ρ d σ = none`, there is `σ'` with
`X.prev ρ d σ = some σ'`, `X.param σ' = residualB (X.param σ) ρ d m`, and
`X.gen σ' = X.gen σ` on the blocks of `σ'`.

The first hypothesis is used only to read `X.system.deriv ρ d σ = none` as the vanishing of
the top power (`JacquetSpectrum.Top.none_iff`). The module states the proposition and does not
prove it.
