# Characters of finite-length admissible representations along composition factors

Module `Langlands.Representation.Character.CompositionFactorCharacter`, namespace
`Langlands.Character`.

## Statement

`CompositionFactorCharacterStatement` (universes `uG` for the group and `uV` for the
representation spaces) says the following. Let `G` be a Hausdorff topological group that is
locally compact and totally disconnected, and let `J` be a smooth complex representation of `G`
(`J : SmoothRep ℂ G`) that is admissible (`J.IsAdmissible`) and of finite length
(`J.HasFiniteLength`: the module `J.representation.asModule` over the group algebra `ℂ[G]` has
finite length). Then there are a natural number `r` and smooth representations
`σ 0, …, σ (r - 1)` of `G`, in the same universe as `J`, such that

- every `σ j` is admissible and irreducible (`(σ j).IsIrreducible`);
- every `σ j` is a subquotient of `J` (`SmoothRep.IsSubquotient (σ j) J`: it is isomorphic to
  `T / S` for invariant subspaces `S ⊆ T` of `J`);
- for every `g ∈ G` and all complex numbers `c 0, …, c (r - 1)`: if each `σ j` has the character
  value `c j` at `g` (`HasCharacterValue (σ j).representation _ g (c j)`), then `J` has the
  character value `∑ j, c j` at `g`.

Here `HasCharacterValue ρ hρ g c` is the Library's local character value
(`Langlands.JacquetLanglands.HasCharacterValue`): for the Borel σ-algebra and every Haar measure
`μ` on `G`, the distribution character `distribution μ ρ hρ` agrees with `c · μ` on the test
functions supported in some open neighbourhood of `g`.

The theorem `compositionFactorCharacter` proves the statement.

The statement does not say that every irreducible subquotient of `J` occurs in the family `σ`,
and an irreducible representation may occur in it several times. In the proof, `σ` consists of
the successive quotients of a composition series of `J`.

## Further results

- `Langlands.Renard.CompactRepresentation.ProjectionDistribution.compactOpenCofinal`: in such a group `G`, every open subgroup contains a compact open
  subgroup.
- `restrictSubrep J T S` is the invariant subspace `S ∩ T` of the subrepresentation
  `SmoothRep.subrepresentation J T`; `restrictSubrepEquiv` identifies it linearly with `S` when
  `S ≤ T`.
- `wellFoundedLT_and_wellFoundedGT`: the invariant subspaces of a finite-length representation
  satisfy both chain conditions.
- `distribution_eq_add_of_isShortExact`: for every Haar measure `μ` (no regularity is assumed)
  and every short exact sequence `0 → A → B → C → 0` of admissible smooth representations in one
  universe, `distribution μ B = distribution μ A + distribution μ C`.
- `distribution_eq_zero_of_subsingleton`: the character of an admissible representation on a
  space with at most one element is `0`.
- `exists_irreducible_subquotients_distribution_sum`: for `G` as above with a Borel σ-algebra
  and `J` admissible of finite length, there are irreducible admissible subquotients `σ j` as in
  the statement with `distribution μ J = ∑ j, distribution μ (σ j)` for every Haar measure `μ`.
- `hasLocalValue_sum`: if distributions `Θ j` have local values `c j` at `x` relative to `μ`,
  then `∑ j, Θ j` has the local value `∑ j, c j` at `x`.
- `exists_irreducible_subquotients_hasCharacterValue`: the statement for a fixed `G`.

## Proof

Every subrepresentation of `J` is admissible: `isAdmissible_iff_of_shortExact` (with the
cofinality of compact open subgroups) applied to `0 → T → J → J/T → 0`.

The main induction runs over the invariant subspaces `T` of `J`, by well-founded induction for
`<`, which is available because `J` is Artinian
(`isFiniteLength_iff_isNoetherian_isArtinian` and the order isomorphism
`Subrepresentation.subrepresentationSubmoduleOrderIso` with `ℂ[G]`-submodules). The claim for
`T` is the distribution identity of `exists_irreducible_subquotients_distribution_sum` for the
representation on `T`.

- If `T = 0`, take `r = 0`; the character of the zero representation is `0`
  (`distribution_eq_zero_of_subsingleton`).
- Otherwise `T` is not minimal, and since `J` is Noetherian there is an invariant subspace
  `S` covered by `T` (`exists_covBy_of_wellFoundedGT`). The quotient `Q = T / S` is irreducible
  (`LengthCriterionProof.isIrreducible_quotientRep_iff`), and `S` and `Q` are admissible by
  `isAdmissible_iff_of_shortExact`. Additivity on `0 → S → T → Q → 0`
  (`distribution_eq_add_of_isShortExact`, with `distribution_eq_of_equivariant` identifying the
  copy of `S` inside `T` with `S`) and the induction hypothesis for `S < T` give the factors of
  `T`: `Q` followed by the factors of `S` (`Fin.cons`). `Q` is a subquotient of `J` by
  definition.

Applying the claim to `T = ⊤` and identifying the subrepresentation on `⊤` with `J`
(`LinearEquiv.ofTop`) gives `exists_irreducible_subquotients_distribution_sum`.

`distribution_eq_add_of_isShortExact` repeats the proof of the Library theorem
`distributionShortExactAdditivity` (trace additivity `FiniteRankEnd.trace_shortExact` for the
integrated actions, which commute with intertwiners by `Hecke.integratedAction_intertwiner`)
without the regularity assumption on `μ`, so that it applies to every Haar measure in
`HasCharacterValue`.

For the character values, equip `G` with its Borel σ-algebra; for a Haar measure `μ` the
distribution of `J` is the sum of those of the `σ j`, and `hasLocalValue_sum` (intersect the
finitely many open neighbourhoods) gives the local value `∑ j, c j`.

## Source

The statement is the standard fact that the character of a finite-length admissible
representation is the sum of the characters of the irreducible representations in a
Jordan–Hölder series. L. Clozel, *The Schwartz space of a reductive p-adic group*, in
*Harmonic Analysis on Reductive Groups* (W. Barker and P. Sally, eds.), Progress in
Mathematics 101, Birkhäuser, 1991, §3, proof of Proposition 4, printed p. 108, uses it for the
normalized Jacquet module: "The representation π̃_N has a Jordan–Hölder sequence composed of
irreducible representations τ of M". The Lean statement records only the consequence for
character values used there, with the local value formulation `HasCharacterValue`.
