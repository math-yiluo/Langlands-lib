# Existence of twisted pseudo-coefficients

The module `Langlands.BaseChange.TwistedPseudoCoefficientExistenceProof` proves

```lean
theorem twistedPseudoCoefficientExistence :
    TwistedPseudoCoefficientExistenceStatement.{u, v, uW}
```

at arbitrary independent field, extension and carrier universes `u`, `v`, `uW`. The
proposition `Langlands.BaseChange.TwistedPseudoCoefficientExistenceStatement` (module
`Langlands.BaseChange.TwistedPseudoCoefficientExistenceStatement`) is the existence of
twisted pseudo-coefficients of Henniart–Lemaire (2011), II.5.13, Proposition, and
Arthur–Clozel (1989), Chapter 1, Corollary 2.10. Let `F` be a nonarchimedean local field
of characteristic zero and `E` a field that is a cyclic `F`-algebra with generator `σ` of
order `l`. Then for every σ-discrete series representation `τ` of `GL_n(E)` on a complex
vector space, every character `χ` of the centre that is the central character of `τ`,
every isomorphism `A` of `τ` onto `τ^σ` and every Haar measure `μ` on `GL_n(E)`, there is
a locally constant compactly supported function `φ` on `GL_n(E)` that is a twisted
pseudo-coefficient of `(τ, A)` with central character `χ` for `μ`. The theorem adds no
hypothesis, and it covers every `n` (including `n = 0`) and every degree `l` (including
`l = 1`).

## Proof

The proof is a composition of published theorems.

1. *Single-group trace realization.* `twistedJacquetTraceRealization` (module
   `Langlands.BaseChange.TwistedJacquetTraceRealizationProof`) proves
   `TwistedJacquetTraceRealizationStatement`: for a standard block Levi of `GL_n(E)` and a
   test function `f` on it there is one test function `φ` on `GL_n(E)` whose twisted trace
   on every irreducible admissible σ-pair equals the twisted trace of `f` on its
   unnormalized Jacquet module with the descended intertwiner (Rogawski 1988,
   Proposition 7.1).
2. *Relative trace realization.* `twistedLeviJacquetTraceRealization_of_single` (module
   `Langlands.BaseChange.TwistedLeviJacquetTraceRealizationReduction`) turns step 1 into
   `TwistedLeviJacquetTraceRealizationStatement`, the same realization for a Levi product
   `M_B` of `GL_n(E)`, a refinement `C` of `B`, and admissible finite-length σ-pairs.
3. *Mackey relations.* `twistedLeviAssociatedInduction` (module
   `Langlands.BaseChange.TwistedLeviAssociatedInductionProof`) proves
   `TwistedLeviAssociatedInductionStatement`, the equality of twisted distributions of
   σ-representations induced from Weyl-associated refinements. It is used at the
   universes `{u, v, uW}` and `{u, v, max v uW}` in
   `twistedLeviJacquetMackey_of_associatedInduction` (module
   `Langlands.BaseChange.TwistedLeviMackeyRelations`), which gives
   `TwistedLeviJacquetMackeyStatement`.
4. *Jacquet descent and the discrete case.* From steps 2 and 3,
   `twistedLeviJacquetDescent_of_prerequisites` (module
   `Langlands.BaseChange.TwistedLeviJacquetDescentAssembly`) proves the Jacquet descent
   identity `TwistedLeviJacquetDescentStatement`, and
   `twistedLeviDiscretePaleyWiener_of_jacquet_prerequisites` (module
   `Langlands.BaseChange.TwistedLeviDiscretePaleyWienerReduction`) proves the discrete case
   of the twisted trace Paley–Wiener theorem on Levi products,
   `TwistedLeviDiscretePaleyWienerStatement`.
5. *Pseudo-coefficients.* `twistedPseudoCoefficientExistence_of_jacquetDescent_discrete`
   (module `Langlands.BaseChange.TwistedPaleyWienerLeviReduction`) takes the two
   statements of step 4. It derives the twisted trace Paley–Wiener theorem for `GL_n(E)`
   (`TwistedTracePaleyWienerStatement`) by the induction on Levi products, using the
   proved inputs `twistedLeviInductionTransfer`, `twistedLeviGoodRestriction`,
   `twistedLeviInducedSpan` and `twistedLeviTraceGood`. It
   then applies `twistedPseudoCoefficientExistence_of_spectrumSplitting` with the proved
   splitting of the twisted spectrum at a σ-discrete orbit,
   `twistedPseudoCoefficientSpectrumSplitting`.

Every statement in steps 1–5 is used at the universes `{u, v, uW}`; the only other
instance is the second application of `twistedLeviAssociatedInduction` in step 3, at
`{u, v, max v uW}`. So the conclusion is the target at `{u, v, uW}`. The Haar measure `μ` and the intertwiner `A`
are those quantified in the target statement. The last step uses them unchanged.

## Sources

- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour GL_n en
  caractéristique non nulle*, Mém. Soc. Math. Fr. 124 (2011), II.5.13, Proposition and
  proof (printed pp. 113–114): pseudo-coefficients from the twisted trace Paley–Wiener
  theorem.
- J. Arthur and L. Clozel, *Simple algebras, base change, and the advanced theory of the
  trace formula*, Annals of Math. Studies 120 (1989), Chapter 1, Corollary 2.10 (printed
  p. 18).
- J. D. Rogawski, *Trace Paley–Wiener theorem in the twisted case*, Trans. Amer. Math.
  Soc. 309 (1988): Proposition 7.1 (printed pp. 219–221) for steps 1–2, Lemma 8.2
  (printed p. 222) for steps 3–4, Propositions 9.1 and 10.1 (printed pp. 223–228) for the
  discrete case, and Proposition 11.2 (printed pp. 228–229) for the induction in step 5.
