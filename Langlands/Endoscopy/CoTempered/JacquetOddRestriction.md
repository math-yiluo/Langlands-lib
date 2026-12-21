# The derivative of order `m - 1` from the restriction laws

Module `Langlands.Endoscopy.CoTempered.JacquetOddRestriction`. Its declarations are in the
namespace `Langlands.Endoscopy.CoTempered`.

Source: Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv:2410.13504), Theorem C.4.4 (1), p. 175. Let `φ` be
tempered and contain `ρ ⊠ S_{2x+1}` with multiplicity `k`, let `π ∈ Π_φ` with
`D^{(k)}_{ρ|·|^x}(π) = 0`, and let `k` be odd. Then `π₁ = D^{(k-1)}_{ρ|·|^x}(π)` is nonzero,
tempered, lies in `Π_{φ₁}` with `φ₁ = φ − (ρ ⊠ S_{2x+1})^{k-1} ⊕ (ρ ⊠ S_{2x-1})^{k-1}`, and its
character on the component group agrees with that of `π`. The proof writes `k = 2l + 1` and
`π = Δ([-x,x]_ρ)^l ⋊ π'` with `π' ∈ Π_{φ'}`, `φ' = φ − (ρ ⊠ S_{2x+1})^{2l}`, and computes the
derivative by Tadić's formula.

The Library states the conclusion of this theorem for a Jacquet spectrum as the data
`JacquetSpectrum.OddPrevious σ ρ d` (`Langlands.Endoscopy.CoTempered.JacquetOddRule`): a
decomposition `D : PreviousDerivative` (`Langlands.Endoscopy.ECR.PreviousDerivative`), a
tempered label `τ` whose code is the image of the smaller label `D.r` under the `l`-th power of
the induction `D.B` by the shorter segment, with parameter
`JacquetBlocks.residualB (X.param σ) ρ d m` and with the generator values of `σ` on its blocks.
This module derives those data from the restriction laws `ECR.PairRestriction`
(`Langlands.Endoscopy.ECR.PairRestriction`) for the two inductions of the proof, through the
Library theorem `PreviousDerivative.restrict_odd`.

Here `d = 2x + 1` is the length of the block, `m = (X.param σ).count (ρ, d)` is its
multiplicity, and `JacquetBlocks.added ρ d k` is `k` copies of `(ρ, d - 2)` when `d > 2` and is
empty when `d = 2`. `PairRestriction S j r A extra` says that every constituent of `A` applied
to `r` is the code of a label `t` with `S.param t = S.param r + extra` whose generator values
agree with those of `r` on the blocks of `r`.

## `JacquetSpectrum.oddPreviousOfRestrict` and `JacquetSpectrum.oddPrevious_of_restrict`

Let `X` be a Jacquet spectrum whose derivative system satisfies Theorem C.4.3
(`X.system.Criterion`; `DerivativeSystem.Criterion` is in
`Langlands.Endoscopy.CoTempered.NeighborSign`). Let `σ r : X.Rep`, `ρ : W`, `d ≥ 2`, let `m` be odd, and let
`X.power ρ d σ m = 0`. Let `D : PreviousDerivative (X.jac ρ d) (X.code σ) m` with
`D.r = X.code r`, let `G` be a cuspidal derivative for `X.jac ρ d` (`CuspidalDerivative`), and
assume

- `PairRestriction X.system X.code r (D.A ^ D.l) (replicate (m - 1) (ρ, d))`, and
- `PairRestriction X.system X.code r (D.B ^ D.l) (JacquetBlocks.added ρ d (m - 1))`.

Then the definition `oddPreviousOfRestrict` constructs a term of `X.OddPrevious σ ρ d`, and the
theorem `oddPrevious_of_restrict` states that this type is nonempty.

The term consists of the given decomposition `D` and the label `τ` described next.
`restrict_odd` gives `X.param σ = X.param r + replicate (m - 1) (ρ, d)` and the existence of a
label `τ`; the definition takes `τ` by `Classical.choose` from this existence statement. The
chosen `τ` satisfies `X.power ρ d σ (m - 1) = single (X.code τ) (m - 1)!`,
`X.param τ = X.param r + added ρ d (m - 1)`, and `X.gen τ c e = X.gen σ c e` for every block
`(c, e)` of `r`.

- `lower`: `PreviousDerivative.odd` writes `X.power ρ d σ (m - 1)` as `(m - 1)!` times
  `(D.B ^ D.l) (single D.r 1)`. Comparing with `single (X.code τ) (m - 1)!` coordinatewise and
  cancelling the positive factor `(m - 1)!` gives `(D.B ^ D.l) (single D.r 1) =
  single (X.code τ) 1`.
- `param`: `residualB (X.param σ) ρ d m = X.param σ − replicate (m - 1) (ρ, d) +
  added ρ d (m - 1)`; substituting the decomposition of `X.param σ` and cancelling gives
  `X.param r + added ρ d (m - 1) = X.param τ`.
- `gen`: a block of `τ` is a block of `r` or a block of `added ρ d (m - 1)`. For a block of `r`
  this is the generator clause of `restrict_odd`. The added blocks are empty when `d = 2`; when
  `d > 2` they equal `(ρ, d - 2)`. The full power vanishes, so `X.system.deriv ρ d σ = none`
  (`JacquetSpectrum.single_of_zero`). Then `DerivativeSystem.Criterion.deriv_eq_none_iff`,
  for `d ≥ 3`, puts `(ρ, d - 2)` in `X.param σ`. It is not a copy of `(ρ, d)`, so it lies in
  `X.param r`, and the generator clause applies again.

The criterion is used only in the last step. It places the lowered block in the smaller
parameter, where the restriction law for `D.A ^ D.l` controls its generator value.

## `JacquetTable.previous_of_restrict`

Let `T : JacquetTable B W` with `T.spectrum.system.Criterion`. Suppose that for all `σ`, `ρ`,
`d ≥ 2` with odd multiplicity `m` and `T.spectrum.power ρ d σ m = 0` there are `r`, `G` and
`D : PreviousDerivative (T.spectrum.jac ρ d) (T.spectrum.code σ) m` satisfying the hypotheses
of `oddPrevious_of_restrict`. Then `T.Previous` holds. This is the premise `JacquetTable.Previous`
of `StarPacketBStatement` (`Langlands.Endoscopy.CoTempered.StarPacketB`).

Proof: apply `oddPrevious_of_restrict` to the data given for each `σ`, `ρ`, `d`.
