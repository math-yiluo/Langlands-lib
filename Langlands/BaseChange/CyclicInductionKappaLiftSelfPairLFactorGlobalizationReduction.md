# Reduction: the self-pair L-factor of a `κ`-lift from globalization and temperedness

The module `Langlands.BaseChange.CyclicInductionKappaLiftSelfPairLFactorGlobalizationReduction`
defines the proposition
`CyclicInductionKappaLiftSelfPairLFactorGlobalizationReductionStatement.{u, v, uV, uW}` and
proves it as `cyclicInductionKappaLiftSelfPairLFactor_of_globalization`.

## The statement

The proposition states that `CyclicInductionKappaLiftSelfPairLFactorStatement.{u, v, uV, uW}`
follows from two statements at the same universe parameters:

1. `CyclicInductionDiscreteSeriesWeakInductionGlobalizationStatement.{u, v, uV, uW}` (module
   `Langlands.BaseChange.CyclicInductionDiscreteSeriesWeakInductionGlobalizationStatement`):
   for a cyclic extension `E/F` of nonarchimedean local fields of characteristic zero, every
   globalization of it by a cyclic extension of number fields `L/K` with the stated conditions
   (at the infinite places, at the distinguished place and at infinitely many split and inert
   places), and an irreducible `κ`-lift `π` of an irreducible square-integrable `τ`, there are
   cuspidal presentations over `K` and `L` whose local components at the distinguished places
   identify with `π` and `τ`, the lower class being a weak induction of the upper class. This
   is the global input of Henniart–Herb, *Automorphic Induction for GL(n) (over Local
   Nonarchimedean Fields)*, Duke Math. J. 78 (1995), 8.14.
2. `CyclicInductionDiscreteSeriesTemperedStatement.{u, v, uV, uW}` (module
   `Langlands.BaseChange.CyclicInductionDiscreteSeriesTemperedStatement`): an irreducible
   `κ`-lift of an irreducible square-integrable representation is tempered (Henniart–Herb 5.3,
   Corollary 2).

The conclusion is Henniart–Herb 5.1, Theorem (b), with `τ' = τ̌`: for an irreducible
square-integrable `τ` of `GL_m(E)`, `m > 0`, and an irreducible admissible `κ`-lift `π` of `τ`
to `GL_{md}(F)`, there are additive characters, additive Haar measures, the residue degree `f`
(`q_E = q_F ^ f`) and L-polynomials `P` of `π × π̌` and `Q_k` of `τ × (τ ∘ σ₀^k)ˇ` (`k < d`)
with `P = ∏_{k<d} Q_k(X^f)`. The page
`Langlands/BaseChange/CyclicInductionKappaLiftSelfPairLFactorStatement.md` gives the exact
formulation. There is no restriction to unramified extensions.

## The proof

The proof composes three theorems of the Library:

- `cyclicInductionDiscreteSeriesPairLFactor_of_inputs.{u, v, uV, uW, uV, uW}` (module
  `Langlands.BaseChange.CyclicInductionDiscreteSeriesPairLFactorReduction`) derives
  `CyclicInductionDiscreteSeriesPairLFactorStatement.{u, v, uV, uW, uV, uW}` (Henniart–Herb
  8.1, Theorem (B): `L(s, π × π') = ∏_k L(s, τ × (τ' ∘ σ₀^k))` for `κ`-lifts `π`, `π'` of
  irreducible square-integrable `τ`, `τ'`) from statements 1 and 2, each taken at the universes
  of both lifts. Since both lifts live in the universes `uV`, `uW` here, statements 1 and 2
  are each passed twice.
- `cyclicInductionKappaLiftContragredient.{u, v, uV, uW}` (module
  `Langlands.BaseChange.CyclicInductionKappaLiftContragredientProof`) proves
  `CyclicInductionKappaLiftContragredientStatement.{u, v, uV, uW}` (Henniart–Herb 4.5,
  Proposition (c)): the smooth contragredient `π̌` of a `κ`-lift `π` of `τ` is a `κ`-lift of
  `τ̌`.
- `cyclicInductionKappaLiftSelfPairLFactor_of_inputs.{u, v, uV, uW}` (module
  `Langlands.BaseChange.CyclicInductionKappaLiftSelfPairLFactorReduction`) derives the
  self-pair statement from these two: it applies the pair identity to `(π, π̌)`, which is
  legitimate because `π̌` and `τ̌` are irreducible, `τ̌` is square-integrable and `π̌` lifts
  `τ̌`, and identifies `τ̌ ∘ σ₀^k` with `(τ ∘ σ₀^k)ˇ`.

This follows the deduction of Theorem 5.1 from Theorem 8.1 and Proposition 4.5 in
Henniart–Herb (printed pp. 150–151); for square-integrable `τ` the twist of Proposition 4.5(b)
is not needed.

## Dependence between the inputs

The module `Langlands.BaseChange.CyclicInductionDiscreteSeriesTemperedReduction` proves
`CyclicInductionDiscreteSeriesTemperedStatement` by `cyclicInductionDiscreteSeriesTempered_of_inputs`
from four statements, one of which is `CyclicInductionKappaLiftSelfPairLFactorStatement`, the
conclusion of this module. That reduction and this one together therefore prove neither
statement: statement 2 has to come from elsewhere. In Henniart–Herb the proof of 5.3,
Corollary 2 (printed p. 152) does not use Theorem 5.1(b): the lift `π` is `κ`-elliptic by
formula (3.11) and Proposition 5.2, hence essentially `κ`-discrete by Corollary 1 of 5.3
(Lemmas 5.3 and 4.6.2), and `κ`-discrete for discrete `τ` by Theorem 5.1(a)(i). The proof of
Theorem 8.1(B) in 8.16 (printed p. 184) uses this `κ`-discreteness of the lift to exclude
cancellation of the L-factors.

The literature source is registered as `henniart-herb-1995-induction`, SHA-256
`5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
