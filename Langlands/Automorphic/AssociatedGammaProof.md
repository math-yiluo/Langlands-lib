# Henniart's Théorème 2.3 for weakly associated cuspidal pairs

Module `Langlands.Automorphic.AssociatedGammaProof`.

## Statement proved

`Langlands.ClassFieldTheory.Global.RelativeWeilGroup.associatedGamma` proves
`Langlands.ClassFieldTheory.Global.RelativeWeilGroup.AssociatedGammaStatement.{u, uV, uP, uQ, uE}`
(module `Langlands.Automorphic.AssociatedFactorStatement`). The theorem has exactly the
statement's type. Its five universe parameters `u`, `uV`, `uP`, `uQ` and `uE` are
arbitrary and independent, and it adds no hypothesis.
[Target statement](AssociatedFactorStatement.md)

The statement is Henniart (2000), Théorème 2.3, for actual cuspidal pairs. Fix:

- an arithmetic class family `c` (`IsArithmeticClassFamily c`);
- a Galois extension `E/F` of number fields in universe `u`, with
  `[CompactSpace (AdeleQuotient F)]`;
- a unitary additive character `ψ` of the adeles of `F` that is trivial on `F`.

Let `S`, `S'` be finite-dimensional complex representations of the relative Weil group
`RelativeWeilGroup c F E`, with carriers in universe `uV`. Let `T`, `T'` be cuspidal
realizations of `GL_(r+1)`, `GL_(t+1)` over `F` with
`IsWeaklyAssociatedClass.{u, uV, uP} S T.isoClass` and
`IsWeaklyAssociatedClass.{u, uV, uP} S' T'.isoClass`. The ranks `r`, `t` are arbitrary,
and no unitarity or irreducibility of `S`, `S'` is assumed. Then the conclusion holds for:

- all spectral presentations `P`, `P'` of `T`, `T'` (universe `uQ`);
- every finite place `v` and all proofs `hI`, `hA`, `hI'`, `hA'` that the local
  components of `P`, `P'` at `v` are irreducible and admissible;
- every place `w` of `E` above `v`, every reciprocity candidate `e` of `E_w` and every
  map `ι` of the local Weil group of `F_v` with `IsLocalRelativeWeilMap v w.1 e ι`, the
  same `ι` for `S` and `S'`;
- every local character `ψv` with `IsCanonicalFiniteAdditiveComponent ψ v ψv`;
- every local-constant system `(eC, ε, hε)` of `F_v`, with `ε` in universe `uE`.

The conclusion is

```lean
IsPairGammaMatch (padicField v) eC ε hε ψv
  ((P.localComponent v).padicClass hI hA) ((P'.localComponent v).padicClass hI' hA')
  (localPairClass S ι) (localPairClass S' ι)
```

that is: a `ψv`-self-dual additive Haar measure of `F_v` exists, and for every such
measure one rational function is both the Jacquet–Piatetski-Shapiro–Shalika pair gamma
factor of the two local components and the arithmetic gamma factor of
`S ∘ ι ⊗ S' ∘ ι` for the given system. In Henniart's notation,
`γ(s, Π_v × Π'_v, ψ_v) = γ(s, S_v ⊗ S'_v, ψ_v)`.

## Proof

The proof is the single term

```lean
associatedGamma_of_inputs
  (cuspidalPairFunctionalEquationFactorization RankinSelbergGlobal.archimedeanFactorization)
  stableTwistPairGammaMatchStatement
```

1. **The reduction.** `associatedGamma_of_inputs` (module
   `Langlands.Automorphic.AssociatedGammaFinal`) is the implication

   ```lean
   Langlands.Global.CuspidalPairGlobalFunctionalEquationStatement.{u, u} →
     StableTwistPairGammaMatchStatement.{u, uV, uE} →
     AssociatedGammaStatement.{u, uV, uP, uQ, uE}
   ```

   [Reduction](AssociatedGammaFinal.md)
2. **First premise: the completed global functional equation.**
   `Langlands.Global.cuspidalPairFunctionalEquationFactorization` (module
   `Langlands.Global.Factors.CuspidalPairPoleFactorizationReduction`) proves

   ```lean
   RankinSelbergGlobal.ArchimedeanFactorizationStatement.{u, uQ} →
     CuspidalPairGlobalFunctionalEquationStatement.{u, uQ}
   ```

   and `Langlands.Global.RankinSelbergGlobal.archimedeanFactorization` (module
   `Langlands.Global.RankinSelberg.ArchimedeanFactorizationProof`) proves
   `ArchimedeanFactorizationStatement.{u, uQ}`, both for arbitrary `u` and `uQ`. Their
   composition is a proof of `CuspidalPairGlobalFunctionalEquationStatement` (module
   `Langlands.Global.Factors.CuspidalPairFunctionalEquationStatement`): the completed
   global Rankin–Selberg functional equation of actual cuspidal pairs over every number
   field. Here it is used with both levels equal to `u`, the level the reduction's
   premise requires; Lean infers this from the expected type.
   [Functional equation from the archimedean factorization](../Global/Factors/CuspidalPairPoleFactorizationReduction.md),
   [archimedean factorization](../Global/RankinSelberg/ArchimedeanFactorizationProof.md),
   [statement of the functional equation](../Global/Factors/CuspidalPairFunctionalEquationStatement.md)
3. **Second premise: the stable local comparison.** `stableTwistPairGammaMatchStatement`
   (module `Langlands.Automorphic.StableTwistGammaMatchProof`) proves
   `StableTwistPairGammaMatchStatement.{u, uV, uE}`: at a p-adic field, for generic
   classes `π`, `π'` and Weil-side classes `X`, `Y` whose determinant characters
   correspond to the central quasi-characters of `π`, `π'`, the gamma factors of
   `π ⊗ χ × π'` and of `(X ⊗ χ) ⊗ Y` agree for every quasi-character `χ` of sufficiently
   large conductor.
   [Stable comparison](StableTwistGammaMatchProof.md)

Applying 1 to 2 and 3 gives the target at the five given levels. Both premises are
theorems without hypotheses, so no functional equation, factor certificate,
continuation, stability, preservation, twist realization, presentation comparison,
self-dual-measure existence or gamma equality remains as a premise of `associatedGamma`.

### What the reduction does with the premises

The reduction follows Henniart's proof of the gamma equality (Henniart 1986, §4.3).

- **Presentations at universe `u`.** From `P`, `P'`, the reduction obtains presentations
  `Q`, `Q'` of `T`, `T'` with factor universe `u` whose local components are irreducible and
  admissible at every finite place (`Automorphic.cuspidalAllLocalIrreduciblePresentationExistence`).
  `Automorphic.CuspidalSpectralPresentation.localComponent_padicClass_eq` identifies
  their local classes at `v` with the classes from `P`, `P'` and the supplied proofs
  `hI`, `hA`, `hI'`, `hA'`. The reduction obtains contragredient realizations `Td`, `Td'`
  from `Automorphic.cuspidalContragredientExistence` and auxiliary presentations
  `Pd₀`, `Pd₀'` from `Automorphic.cuspidalDualPresentationExistence`. It then applies
  `Automorphic.cuspidalAllLocalIrreduciblePresentationExistence` to the auxiliary
  presentations to obtain `Qd`, `Qd'` with factor universe `u` and irreducible and admissible
  components at every finite place.
- **Weak association and central characters.** Weak association passes from the classes
  to `Q`, `Q'` (`IsWeaklyAssociatedClass.presentation`) and to the duals `S^∨`, `S'^∨`
  with `Qd`, `Qd'` (`presentedContragredientAssociation`).
  `associatedCentralCharacter` gives Hecke characters `ω`, `ω'` that are the central
  characters of `T`, `T'` and whose reciprocity characters are `det S`, `det S'`.
- **Global data.** `ψ` is nontrivial because its component `ψv` is. The initial
  application of the functional equation uses `Q`, `Q'`, `Qd`, `Qd'`. It supplies a
  finite factor choice with additive components and self-dual measures at all finite
  places, as well as archimedean additive components and parameters for the four
  realizations.
- **Completed equations of the twisted families.** For each Hecke character `χ` trivial
  at infinity, `AutomorphicTwistSetup.exists_engineInputs` applies the functional equation
  to `(T ⊗ χ, T')` and its contragredients `Td ⊗ χ⁻¹` and `Td'`. It uses the determinant
  twists of `Q` by `χ` and of `Qd` by `χ⁻¹`, together with `Q'` and `Qd'`. The untwisted
  and twisted presentations all have factor universe `u`, so every application of
  `CuspidalPairGlobalFunctionalEquationStatement` uses `.{u, u}`. This gives a finite set outside
  which the twisted factor choice is unramified and yields `HeckeEulerFamily.HasEngineInputs`
  for the automorphic family on every finite superset.

  `ArithmeticTwistSetup.exists_engineInputs` applies `relativeWeilTwistFunctionalEquation`
  to `S`, `S'` with the arithmetic local factors of `(S ⊗ χ) ⊗ S'`, where the twist
  uses the reciprocity character of `χ`. The local factor construction uses
  `Correspondence.arithmeticPairEpsilonExistence`. These inputs apply to
  finite-order `χ` trivial at infinity and to finite sets containing the arithmetic
  base set and all finite places where `χ` ramifies. `commonTwistEulerInputs_families`
  combines the inputs of both families on one finite set for two finite-order Hecke
  characters trivial at infinity.
- **Isolation of `v` and stability.** `hasHeckeGammaCertificate_setups` assembles a
  certificate (`HasHeckeGammaCertificate`) at `v` for the bad set `{v} ∪ W₁ ∪ W₂`, where
  outside `W₁`, `W₂` the representations `S`, `S'` match the spectral systems. It uses
  the stability of the gamma factors at the bad places under deeply ramified twists
  (`ramifiedGammaStability_families`, where the second premise and the local genericity
  `Automorphic.CuspidalPairPartialGamma.localGenericity` enter), the principal-series
  comparison away from the bad set (`outsideGammaStability_families`, from
  `principalSeriesPairGammaMatchStatement`), and the preservation of the archimedean and
  the finite factors under the relevant twists (`infinityGammaPreservation_families`,
  `finiteGammaPreservation_families`). The certificate also carries the two original
  rational factors and their continuations at `v`. In
  `isPairGammaMatch_of_heckeGammaCertificate`, `heckeTwistComparison` uses
  `ramifiedTwistIsolation` to choose the two finite-order characters. The first is deeply
  ramified at all places in the bad set and gives equality of the archimedean products.
  The second is trivial at `v` and deeply ramified at the other places in the bad set.
  It gives meromorphic equality of the untwisted gamma functions at `v`.
  `germRationalComparison` then identifies their two rational gamma factors.
  [Reduction to the two twists](AssociatedGammaHeckeReduction.md)

### Conventions of the conclusion

- *Additive character.* The local character is the canonical finite component of the
  global `ψ`: `ψv x = ψ (0, single v x)`, for the canonical topology of `padicField v`.
  The reduction checks that the finite factor choice supplied by the functional equation
  has this component at `v` (`isCanonicalFiniteAdditiveComponent_unique`).
- *Self-dual measures.* `IsPairGammaMatch` requires a `ψv`-self-dual Haar measure and the
  equality for every such measure `ν`. The finite factor choice carries a self-dual
  measure at every finite place; at `v` it gives the required existence. For an
  arbitrary `ν`, the reduction replaces the measure at `v` by `ν` (with
  `Function.update`) before building the two families.
- *Local maps and systems.* At `v` the reduction places the given `(w, e, ι)` and the
  given system `(eC, ε, hε)`, and at the other finite places data that exist by
  `exists_localWeilData` and `exists_localSystem`. The conclusion is therefore about
  exactly the supplied local map and system.
- *Local factors.* The automorphic factor is the Jacquet–Piatetski-Shapiro–Shalika pair
  gamma factor at `(ψv, ν)` (`IsAutomorphicPairGammaFactor`). The arithmetic factor is
  the gamma factor of `S ∘ ι ⊗ S' ∘ ι` for the given system
  (`IsArithmeticPairGammaFactor`).

## Check

A compilation of this module, with declaration inspection, reported 0 errors and 0
warnings. The theorem has universe parameters `u`, `uV`, `uP`, `uQ`, `uE` and depends
only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Sources

Provenance: *derived*. The proof combines the Library theorems named above. The full
correspondence between the Lean statement and the sources is in
`AssociatedFactorStatement.md`, "Source correspondence".

- G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur un corps
  p-adique*, Invent. Math. 139 (2000), 439–455 (`henniart-2000-simple-proof`), SHA-256
  `be283c3e8187f1eed365537c72379c3e06e7791756954c2ac783c6beea2979de`. §2.1, printed
  p. 444 (PDF p. 6): the global additive character `ψ` trivial on `F`. §2.2, printed
  p. 444 (PDF p. 6): association. §2.3, printed pp. 444–445 (PDF pp. 6–7): Théorème 2.3,
  the statement proved here. Henniart notes that its proof uses the global functional
  equations of pair L-functions.
- G. Henniart, *On the local Langlands conjecture for GL(n): the cyclic case*, Ann. of
  Math. 123 (1986), 145–203 (`henniart-1986-cyclic`), SHA-256
  `096fba993b7368b1af9f7cc1f0c053e5436ba447f291c2acd402f058eb44b0ba`. Theorem 4.1,
  printed p. 157 (PDF p. 14), is the result Henniart (2000) cites for Théorème 2.3.
  Lemma 4.2, printed p. 158 (PDF p. 15), gives the stability of factors under highly
  ramified twists; the second premise is its counterpart here. §4.3, printed
  pp. 158–159 (PDF pp. 15–16), proves Theorem 4.1 by comparing the twisted global
  functional equations and isolating one place. The reduction's route follows this
  proof.
- The global functional equation of the first premise is the completed global
  Rankin–Selberg equation in the form of J. W. Cogdell, *Analytic theory of L-functions
  for GLₙ* (2004), Theorem 4.1 (`cogdell-2004-analytic-theory-gln`); its sources and
  normalizations are in `CuspidalPairFunctionalEquationStatement.md`.
