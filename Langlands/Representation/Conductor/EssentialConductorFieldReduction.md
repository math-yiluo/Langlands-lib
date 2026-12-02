# The essential-vector and conductor theorems, one field at a time

Module `Langlands.Representation.Conductor.EssentialConductorFieldReduction`, namespace
`Langlands.Conductor`.

The published propositions `EssentialVectorStatement`, `ConductorExponentStatement` and
`EssentialVectorLevelStatement` ([`EssentialStatement`](EssentialStatement.md)) and the
existence half `EssentialVectorExistence`
([`EssentialConductorReduction`](EssentialConductorReduction.md)) quantify over every
nonarchimedean local field. The published reductions of `EssentialConductorReduction`
take existence over every field as their premise, but each of their proofs applies it
only to the field at hand. This module gives the propositions for one field `F` and
proves the reductions with existence over `F` as the only field-specific premise.

## Contents

The four propositions below take a field `F : Type uF` with `[Field F] [ValuativeRel F]
[TopologicalSpace F] [IsNonarchimedeanLocalField F]`. The binders after the field and the
conclusion are copied verbatim from the general proposition named; the lemmas
`essentialVectorExistence_iff`, `essentialVectorStatement_iff`,
`conductorExponentStatement_iff` and `essentialVectorLevelStatement_iff` state that each
general proposition is the per-field one at every field, and hold by `Iff.rfl`.

- `EssentialVectorExistenceAt F`: `EssentialVectorExistence` at `F`. Under Jacquet's
  normalizations `h`, every nonzero Whittaker model of an irreducible admissible generic
  representation of `GL_(n+2)(F)` contains an essential vector.
- `EssentialVectorAt F`: `EssentialVectorStatement` at `F` (exactly one essential
  vector).
- `ConductorExponentAt F`: `ConductorExponentStatement` at `F`.
- `EssentialVectorLevelAt F`: `EssentialVectorLevelStatement` at `F`.

The theorems, all for a fixed `F`:

- `essentialVectorExistenceAt_of_generationAt F hgen`: `EssentialVectorExistenceAt F`
  from `hgen : SphericalLFactorGenerationAt F`
  ([`SphericalLFactorGenerationFieldReduction`](SphericalLFactorGenerationFieldReduction.md)).
  For `π`, `ℓ` and `h`, `hgen` gives the JPSS polynomial `P` of `L(s, π × 1)` and the
  clauses of convergence, of the Laurent numerator and of generation. These are the
  hypotheses `hP`, `hconv`, `hpoly`, `hgen` of the published
  `exists_isEssentialVector_of_jpss`
  ([`EssentialExistenceReduction`](EssentialExistenceReduction.md)); its smoothness
  hypothesis is part of `IsGeneric`. This is the existence proof of Jacquet 2012,
  sections 1–3 (printed pages 517–523). Section 1 gives convergence and Lemma 4
  (printed page 519; the family `W_j` and the exponents are chosen for each fixed tuple of
  Satake parameters, as in the last clause, `∀ x, ∃ …`). Section 2 gives the Laurent
  polynomial numerators and Lemma 5 (printed pages 519–523). Section 3 applies the
  Nullstellensatz (printed page 523) to the identity of Lemma 4 multiplied by
  `∏_i P(X x_i)`, evaluated at `X = 1`. The published proof then averages the
  numerator-one vector over the compact open subgroup `GL_(n+1)(𝔒)` of `GL_(n+1)(F)`,
  acting by `k ↦ π(diag(k, 1))`, which gives the restriction invariance that
  `IsEssentialVector` also requires.
- `essentialVectorAt_of_existenceAt F hex hmir`: `EssentialVectorAt F` from
  `EssentialVectorExistenceAt F` and `MirabolicRestrictionInjectivityStatement`. The
  proof is that of the published `essentialVectorStatement_of_existence`: existence from
  `hex`, uniqueness from the published `existsUnique_isEssentialVector_of_exists` with
  injectivity from `hmir` at `F`.
- `essentialVectorLevelAt_of_existenceAt F hex hmir hdual`: `EssentialVectorLevelAt F`
  from existence at `F`, `hmir` and `EssentialDualComparisonStatement`. The proof is that
  of the published `essentialVectorLevelStatement_of`. `hex` at `F` gives an essential
  vector `w'` of the inverse-transpose pullback of `π` for `ψ.scale (-1)`; `hdual` at `F`
  gives `C` with `W̃(g) = C w'(g diag(ϖ^m, …, ϖ^m, 1))`; both vectors are fixed by the
  integral Jacquet mirabolic (`IsEssentialVector.mem_jacquetFixedVectors`,
  `IsEssentialVector.right_jacquet_invariant`); and the published
  `mem_levelFixedVectors_of_rankInclusion_dual_comparison` puts `w` in the level-`m`
  fixed space (JPSS 1981, (5.2) and (5.3)).
- `conductorExponentAt_of_existenceAt F hex hmir hdual hmin heps`:
  `ConductorExponentAt F` from existence at `F` and the all-field statements `hmir`,
  `hdual`, `ConductorMinimalityStatement` and `TrivialCharacterEpsilonStatement`. The
  proof is that of the published `conductorExponentStatement_of`, with existence used at
  `F` only:
  - rank one is the published `conductorExponent_rankOne_of_localTate` with
    `GodementJacquet.localTateConductor`;
  - in rank `k + 2` the proof equips `GL_(k+1)(F)`, its unipotent subgroup and the
    quotient with their Borel σ-algebras and takes the published quotient measure
    `unipotentQuotientHaar F k`, which with the given `q`, `ϖ`, `abv`, `ψ` is a Jacquet
    normalization. `heps` gives the epsilon factor `c q^(-ms)` with `m ∈ ℤ`; `hex` gives
    essential vectors of `π` and of its dual; `hdual` and the published
    `right_level_toNat_invariant_of_dual_comparison` give `m ≥ 0`;
    `essentialVectorLevelAt_of_existenceAt` fixes the essential vector at level `m`;
    `hmin` excludes nonzero fixed vectors below level `m` and makes every level-`m` fixed
    vector a multiple of the essential vector (published
    `exists_eq_smul_of_mem_levelFixedVectors`); and the published
    `isNewvectorConductor_and_finrank_of_essential` gives `IsNewvectorConductor π m` and
    `finrank (levelFixedVectors π m) = 1` (JPSS 1981, (5.3)).

Every rank-`k + 2` step applies `hex` only at `F`: to `π` and to its inverse-transpose
pullback, a representation of the same group over the same field.

## Use

Over a p-adic field `K`, the published `padicSphericalLFactorGeneration` gives
`SphericalLFactorGenerationAt K.Carrier`, so the theorems above give the three
propositions at `K.Carrier`; this is the proof of `PadicEssentialConductorStatement`
([`PadicEssentialConductorProof`](PadicEssentialConductorProof.md)).

## Sources

- H. Jacquet, *A correction to Conducteur des représentations du groupe linéaire*,
  Pacific J. Math. 260 (2012), 515–525, literature ID
  `jacquet-2012-conductor-correction`: Theorem 1 and the uniqueness clause after it,
  printed page 517; the existence proof, sections 1–3, printed pages 517–523
  (Lemma 4 on page 519, Lemma 5 in section 2, the Nullstellensatz in section 3 on
  page 523).
- H. Jacquet, I. I. Piatetski-Shapiro and J. Shalika, *Conducteur des représentations du
  groupe linéaire*, Math. Ann. 256 (1981), 199–214, literature ID
  `jpss-1981-conductor`: Théorème (5.1), printed page 211, and its proof (5.2)–(5.3),
  printed pages 211–214.

## Lean checks

The module compiles with no errors or warnings, with no `sorry` and no new axiom.
