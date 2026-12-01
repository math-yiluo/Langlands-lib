# Henniart's Théorème 2.3 over totally complex fields

## Statement proved

`Langlands.ClassFieldTheory.Global.RelativeWeilGroup.associatedGammaTC` proves
`Langlands.ClassFieldTheory.Global.RelativeWeilGroup.AssociatedGammaTCStatement.{u, uV, uP, uQ, uE}`
(module `Langlands.Automorphic.AssociatedFactorTCStatement`). The theorem has exactly the
statement's type. Its five universe parameters `u`, `uV`, `uP`, `uQ` and `uE` are
arbitrary and independent, and it adds no hypothesis.
[Target statement](AssociatedFactorTCStatement.md)

The statement is Henniart (2000), Théorème 2.3, for totally complex base fields. Fix:

- an arithmetic class family `c` (`IsArithmeticClassFamily c`);
- a Galois extension `E/F` of number fields with `F` totally complex and
  `[CompactSpace (AdeleQuotient F)]`;
- a unitary additive character `ψ` of the adeles of `F` that is trivial on `F`.

Let `S`, `S'` be finite-dimensional representations of the relative Weil group
`RelativeWeilGroup c F E`. Let `T`, `T'` be cuspidal realizations with
`IsWeaklyAssociatedClass S T.isoClass` and `IsWeaklyAssociatedClass S' T'.isoClass`.
Then the conclusion holds for:

- all spectral presentations `P`, `P'` of `T`, `T'` (universe `uQ`);
- every finite place `v` at which their local components are irreducible and
  admissible (hypotheses `hI`, `hA`, `hI'`, `hA'`);
- every local map `ι` of the local Weil group of `F_v` with
  `IsLocalRelativeWeilMap v w.1 e ι`;
- every local character `ψv` with `IsCanonicalFiniteAdditiveComponent ψ v ψv`;
- every local-constant system `(eC, ε, hε)` of `F_v`.

The conclusion is

```lean
IsPairGammaMatch (padicField v) eC ε hε ψv
  ((P.localComponent v).padicClass hI hA) ((P'.localComponent v).padicClass hI' hA')
  (localPairClass S ι) (localPairClass S' ι)
```

that is, `γ(s, Π_v × Π'_v, ψ_v) = γ(s, S_v ⊗ S'_v, ψ_v)` as rational functions of
`q^{-s}`, for every `ψ_v`-self-dual Haar measure.

## Proof

The proof is the single term

```lean
associatedGammaReductionTC cuspidalPairGlobalFunctionalEquationTC
```

1. **The reduction.** `associatedGammaReductionTC` (module
   `Langlands.Automorphic.AssociatedGammaTCReductionProof`) proves
   `AssociatedGammaReductionTCStatement.{u, uV, uP, uQ, uE}` (module
   `Langlands.Automorphic.AssociatedFactorTCReductionStatement`). This is the implication

   ```lean
   Langlands.Global.CuspidalPairGlobalFunctionalEquationTCStatement.{u, u} →
     AssociatedGammaTCStatement.{u, uV, uP, uQ, uE}
   ```

   [Reduction](AssociatedGammaTCReductionProof.md)
2. **The premise.** `cuspidalPairGlobalFunctionalEquationTC` (module
   `Langlands.Global.Factors.CuspidalPairGlobalFunctionalEquationTCProof`) proves
   `CuspidalPairGlobalFunctionalEquationTCStatement.{u, uQ}` for arbitrary `u` and `uQ`.
   Here it is used with both levels equal to `u`, the level the reduction's premise
   requires. That is the completed global Rankin–Selberg functional equation of cuspidal
   pairs over every totally complex number field.
   [Global functional equation](../Global/Factors/CuspidalPairGlobalFunctionalEquationTCProof.md)

Applying 1 to 2 gives the target at the five given levels.

### What the reduction does with the premise

The reduction follows Henniart's proof of the gamma equality (Henniart 1986, §4.3) along
the published `associatedGamma_of_inputs`. The proved premise enters through the following
steps.

- **Presentations at universe `u`.** `P`, `P'` are replaced by presentations `Q`, `Q'` of
  `T`, `T'` in universe `u` whose local components are irreducible and admissible at every
  finite place (`Automorphic.cuspidalAllLocalIrreduciblePresentationExistence`). The
  local classes at `v` do not change
  (`Automorphic.CuspidalSpectralPresentation.localComponent_padicClass_eq`). The functional
  equation is applied only to `Q`, `Q'` and to presentations `Qd`, `Qd'` of contragredients,
  all in universe `u`, so the premise is needed only at `{u, u}`.
- **One exceptional set for both completed equations.** For each Hecke character `χ` that
  is trivial at infinity, the premise is applied at `F` to the twisted pair
  `(T ⊗ χ, T')`, with the contragredients `Td ⊗ χ⁻¹` and `Td'`. It gives a finite set of finite places outside which the twisted finite
  factor choice is unramified, together with the completed equation for that choice.
  `FinitePairFactorChoice.exists_engineInputs_cuspidal` turns this equation into the
  engine inputs (`HeckeEulerFamily.HasEngineInputs`: partial L-functions with Euler
  products and the functional equation) on every larger finite set. On the arithmetic
  side, the published `ArithmeticTwistSetup.exists_engineInputs` gives the engine inputs
  of the twisted Weil-group family. For two such characters,
  `commonTwistEulerInputs_families_tc` combines these sets, the ramification sets of the
  characters, the weak-association sets and the exceptional sets of the presentations
  into one finite set `B`. Both families satisfy their completed equations on `B`, and
  outside `B` their L-factors and dual L-factors agree
  (`lFactor_eq_of_unramified`, `dualLFactor_eq_of_unramified`).
- **Isolation of `v` and stability.** `hasHeckeGammaCertificate_setups_tc` assembles the
  certificate at `v` for the bad set `{v} ∪ W₁ ∪ W₂`, where `W₁`, `W₂` are the
  weak-association sets of `S`, `S'`. It uses the published stability comparisons:
  stability of the gamma factors at the bad places under deeply ramified twists
  (`ramifiedGammaStability_families`, which uses the Library theorem
  `stableTwistPairGammaMatchStatement`), and the principal-series comparison away from
  the bad set (`outsideGammaStability_families`).
  `isPairGammaMatch_of_heckeGammaCertificate` (module
  `Langlands.Automorphic.AssociatedGammaHeckeReduction`) then compares the two families
  under two finite-order Hecke characters trivial at infinity. The first is deeply
  ramified at every bad place. The second is deeply ramified at the bad places other
  than `v` and trivial at `v`. The comparison gives equality of the untwisted gamma
  factors at `v`.

### Conventions of the conclusion

- *Additive character.* The local character is the canonical finite component of the
  global `ψ`: `ψv x = ψ (0, single v x)`. The reduction checks that the finite factor
  choice supplied by the premise has this component at `v`
  (`isCanonicalFiniteAdditiveComponent_unique`). The global `ψ` is nontrivial because
  `ψv` is.
- *Self-dual measures.* `IsPairGammaMatch` requires a `ψv`-self-dual Haar measure and the
  equality for every such measure `ν`. The finite factor choice supplied by the premise
  carries a self-dual measure at every finite place (`measure_spec`); at `v` it gives
  the required existence. For an arbitrary `ν`, the reduction replaces the measure at `v`
  by `ν` (with `Function.update`) before building the two families.
- *Local factors.* The automorphic factor is the Jacquet–Piatetski-Shapiro–Shalika pair
  gamma factor at `(ψv, ν)` (`IsAutomorphicPairGammaFactor`). The arithmetic factor is the
  gamma factor of `S ∘ ι ⊗ S' ∘ ι` for the given system `(eC, ε, hε)`
  (`IsArithmeticPairGammaFactor`). The reduction places the given local map `ι` and the
  given system at `v`, so the conclusion is about exactly these data.

## Check

A compilation of this module, with declaration inspection, reported 0 errors and 0
warnings. The theorem has universe parameters `u`, `uV`, `uP`, `uQ`, `uE` and depends
only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Sources

Provenance: *derived*. The proof combines the two Library theorems above. The full
correspondence between the Lean statement and the sources is in
`AssociatedFactorStatement.md`, "Source correspondence". The totally complex form is
explained in `AssociatedFactorTCStatement.md`.

- G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur un corps
  p-adique*, Invent. Math. 139 (2000), 439–455 (`henniart-2000-simple-proof`), SHA-256
  `be283c3e8187f1eed365537c72379c3e06e7791756954c2ac783c6beea2979de`. §2.1, printed
  p. 444 (PDF p. 6): the global additive character `ψ` trivial on `F`. §2.2, printed
  p. 444 (PDF p. 6): association. §2.3, printed pp. 444–445 (PDF pp. 6–7): Théorème 2.3,
  the statement proved here for totally complex `F`. Henniart notes that its proof uses
  the global functional equations of pair L-functions.
- G. Henniart, *On the local Langlands conjecture for GL(n): the cyclic case*, Ann. of
  Math. 123 (1986), 145–203 (`henniart-1986-cyclic`), SHA-256
  `096fba993b7368b1af9f7cc1f0c053e5436ba447f291c2acd402f058eb44b0ba`. Theorem 4.1,
  printed p. 157 (PDF p. 14), is the result Henniart (2000) cites for Théorème 2.3.
  Lemma 4.2, printed p. 158 (PDF p. 15), gives the stability of factors under highly
  ramified twists. §4.3, printed pp. 158–159 (PDF pp. 15–16), proves Theorem 4.1 by
  comparing the twisted global functional equations and isolating one place. The
  reduction's route follows this proof.
