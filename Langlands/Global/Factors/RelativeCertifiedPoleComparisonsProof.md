# Certified local pole comparisons for witnessed relative pairs: proof

Module `Langlands.Global.Factors.RelativeCertifiedPoleComparisonsProof`.

`Langlands.Global.PoleComparison.relativeCertifiedPoleComparisons` proves
`Langlands.Global.PoleComparison.RelativeCertifiedPoleComparisonsStatement.{uF, uW, uP}`
(module `Langlands.Global.Factors.RelativeCertifiedPoleComparisonsStatement`) at all
three universe levels, with no hypothesis. For all number fields `E/F` Galois with
`[CompactSpace (AdeleQuotient F)]`, every arithmetic fundamental class family `c`,
every finite place `v` of `F` and every nontrivial additive character `ψ` of `F_v`,
the witnessed relative pairs at `v` admit certified pole comparisons: a self-dual
measure exists, and for every self-dual measure there are dual classes, certified
automorphic pair L-polynomials and regular comparison data whose completed germs agree
at `0`, while both pair factors have order at `0` equal to minus the respective
pairing.

## Route

The proof follows Henniart (2000), proof of Lemme 2.8, printed pp.447–448 (PDF
pp.9–10), with Corollaire 2.3, printed pp.444–445 (PDF pp.6–7), in place of the
Corollaire of §2.4: G. Henniart, *Une preuve simple des conjectures de Langlands pour
GL(n) sur un corps p-adique*, Invent. Math. 139 (2000), 439–455, registered as
`henniart-2000-simple-proof`. The temperedness that the Corollaire of §2.4 obtains from
Théorème 2.4 holds directly for witnessed generators, whose local components have
unitary supercuspidal support (see the Markdown of
`Langlands.Global.Factors.RelativeCertifiedPoleComparisonsReduction`).

The proof has two steps.

1. **Corollaire 2.3 at the universes of the witnessed generators.** The proof
   establishes `RelativeWeilGroup.AssociatedTemperedFactorStatement.{uF, uW, uP, uP, 0}`
   from proved Library theorems:
   - `cuspidalPairFunctionalEquationFactorization` applied to
     `RankinSelbergGlobal.archimedeanFactorization` gives the completed global
     Rankin–Selberg functional equation of cuspidal pairs,
     `CuspidalPairGlobalFunctionalEquationStatement.{uF, uF}` (J. W. Cogdell, *Analytic
     theory of L-functions for GLₙ* (2004), proof of Theorem 4.1, registered
     `cogdell-2004-analytic-theory-gln`);
   - `RelativeWeilGroup.associatedGamma_of_inputs` applied to that equation and to
     `RelativeWeilGroup.stableTwistPairGammaMatchStatement` gives Henniart's
     Théorème 2.3, `AssociatedGammaStatement.{uF, uW, uP, uP, 0}`;
   - `RelativeWeilGroup.associatedTemperedFactor_of_gamma_and_existence` applied to
     Théorème 2.3, `LocalClassField.commonClosureReciprocityExistence` and
     `LocalFactor.NonabelianSystem.exists_system` gives Corollaire 2.3.
   The universe of the local-constant systems is `0`: the target does not mention
   local-constant systems, and the equality of pairings uses only the L-factor part
   of the pair factor match.
2. **Lemme 2.8.** `relativeCertifiedPoleComparisons_of_temperedFactor` (module
   `Langlands.Global.Factors.RelativeCertifiedPoleComparisonsReduction`) derives the
   target from Corollaire 2.3: Corollaire 2.3 gives the equality of the Weil and
   automorphic pairings of any two witnessed generators, and
   `relativeCertifiedPoleComparisons_of_pairing_eq` (module
   `Langlands.Global.Factors.RelativeWitnessedPoleOrder`) turns that equality into the
   certified pole comparisons for every nontrivial `ψ` and every self-dual measure.

## Modules of the proof

- `Langlands.Global.Factors.RelativePoleOrderAnalytic`: orders at `s = 0` of rational
  functions of `q^{-s}`, and the regular comparison data.
- `Langlands.Global.Factors.RelativeArithmeticPoleOrder`: the arithmetic pole formula
  for unitary Weil classes.
- `Langlands.Global.Factors.RelativeAutomorphicPoleOrder`: the automorphic pole formula
  for unitary supercuspidal supports (Jacquet, Piatetski-Shapiro and Shalika 1983,
  Propositions 8.1 and 8.4, registered `jpss-1983-rankin-selberg`, with the
  equal-rank condition of 8.1(ii) read with the contragredient as in Henniart 2002,
  §3.3, registered `henniart-2002-characterization`).
- `Langlands.Global.Factors.RelativeWitnessedPoleOrder`: both pole formulas for
  witnessed generators and `relativeCertifiedPoleComparisons_of_pairing_eq`.
- `Langlands.Global.Factors.RelativeCertifiedPoleComparisonsReduction`: the equality of
  pairings from Corollaire 2.3.
- This module: the final theorem.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
