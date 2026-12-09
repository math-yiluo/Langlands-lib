# Reduction of character-twisted distributions to irreducibles

The module `Langlands.BaseChange.TwistedCharacter.CharacterTwistDevissage` is the analogue, for
twists by a character, of the module `Langlands.BaseChange.TwistedCharacter.Devissage`, which
treats operators twisted by an automorphism of the group.

Let `G` be a group and `χ : G → ℂ` a function with nonzero values. An endomorphism `T` of a
representation `ρ` of `G` is *`χ`-twisted* when

```text
ρ(g) ∘ T = χ(g) · (T ∘ ρ(g))   for every g ∈ G.
```

For `G = GL_n(F)` and `χ = κ ∘ det` these are the operators of `IsKappaIntertwiner` (without the
condition `T ≠ 0`). The twisted distribution of an admissible representation `ρ` with such an
operator is `φ ↦ tr(ρ(φ) ∘ T)` (`twistedDistribution`, module
`Langlands.BaseChange.TwistedCharacter.Basic`).

## Contents

- `characterTwistedImage` and `characterTwistedPreimage`: the image and, when `χ` has nonzero
  values, the preimage of an invariant subspace under a `χ`-twisted endomorphism are invariant
  subspaces, since `ρ(g)(T v) = χ(g) T(ρ(g) v)`.
- `characterTwistedImage_eq_bot_or_isAtom`: a `χ`-twisted endomorphism maps an irreducible
  invariant subspace to `0` or to an irreducible invariant subspace (the preimage of an invariant
  subspace of the image, intersected with the source, is `0` or everything).
- `map_socle_le_of_character_twisted`: a `χ`-twisted endomorphism maps the socle `socle ρ` (the
  sum of the irreducible invariant subspaces, `socle_eq_iSup_atoms`) into itself.
- `exists_irreducible_diagonal_resolution` gives the inclusions and projections of a finite
  decomposition of a Noetherian semisimple representation into irreducible subrepresentations.
  `characterTwistedEnd_diagonal_covariance` shows that each diagonal endomorphism satisfies the
  same covariance equation.
- `twistedDistribution_mem_of_semisimple_character`: for a Noetherian semisimple admissible
  smooth representation `B` with a `χ`-twisted endomorphism `T`, the twisted distribution of
  `(B, T)` lies in every subspace `L` of distributions that contains the twisted distributions of
  all `χ`-twisted endomorphisms of the irreducible smooth representations embedding in `B`.
  The proof writes `B` as a finite internal direct sum of irreducible invariant subspaces `S_i`,
  resolves the identity by the inclusions `j_i` and projections `q_i`, and uses
  `twistedDistribution_eq_sum_diagonal`: the trace is the sum of the traces of the diagonal
  components `q_i ∘ T ∘ j_i`, each a `χ`-twisted endomorphism of the irreducible `S_i`.
- `subrepresentationRestrictEnd` and `quotientDescendEnd`: the endomorphisms induced by `T` on a
  `T`-stable invariant subspace and on the quotient by it; `subrepresentationRestrictEnd_twisted`
  and `quotientDescendEnd_twisted` show that they are again `χ`-twisted.
- `CharacterTwistedEndSocleInductionStatement` and `characterTwistedEnd_socle_induction` give
  an induction principle for properties of admissible smooth representations equipped with
  `χ`-twisted endomorphisms. The property is required for subsingleton representations and for
  finite-length semisimple subrepresentations of quotients of the original representation. It
  must pass to a representation from the restriction and quotient associated to an invariant
  subspace preserved by the endomorphism.
- `CharacterTwistedDistributionConstituentSpanStatement` and its proof
  `twistedDistribution_mem_of_finiteLength_character`: for a locally compact, Hausdorff, totally
  disconnected topological group `G` with Borel σ-algebra, a left-invariant measure `μ` finite on
  compact sets, `χ` with nonzero values, an admissible smooth representation `B` of finite length
  and a `χ`-twisted endomorphism `T` of `B`, the twisted distribution of `(B, T)` lies in every
  subspace `L` of distributions containing the twisted distributions of all `χ`-twisted
  endomorphisms `A` of the admissible irreducible smooth subquotients `D` of `B` (in the same
  carrier universe as `B`).

## Proof of the finite-length statement

The induction principle follows `twistedDistribution_mem_of_finiteLength`. It proves the claim for every
smooth quotient `Q` of `B` (given by a surjective intertwiner `p` from `B`) and every
`χ`-twisted endomorphism of `Q`, by well-founded induction on the kernel of `p` ordered by
reverse inclusion; the order is well founded since `B` is Noetherian.

- If `Q = 0`, the claim is the subsingleton case.
- If `Q` is nonzero, it has finite length, so it is Artinian and its socle `R` is nonzero
  (`socle_ne_bot_of_artinian`). The operator maps `R` into itself
  (`map_socle_le_of_character_twisted`), so it restricts to `R` and descends to `Q / R`; both
  are admissible (`isAdmissible_iff_of_shortExact`) and the induced operators are `χ`-twisted.
- The socle is a semisimple subrepresentation of `Q`, and `Q / R` is the quotient of `B` by
  the strictly larger kernel of `B → Q → Q / R`. The semisimple case and the induction
  hypothesis give the property for both terms of the extension.

For the constituent span statement, take the property to be membership of the twisted
distribution in `L`. The subsingleton representation has zero trace. The semisimple case
uses `twistedDistribution_mem_of_semisimple_character`, and each irreducible summand is
a subquotient of `B` by `isSubquotient_of_injective_of_surjective`. Additivity along the
short exact sequence follows from `twistedDistribution_shortExact`.

## Sources

The argument is the dévissage of twisted traces along exact sequences in G. Henniart and
B. Lemaire, *Changement de base et induction automorphe pour GL_n en caractéristique non
nulle*, Mém. SMF 124 (2011), II.5.2 and II.5.4, Remarque, used there for automorphisms; here the
operators are twisted by the character `χ`, as are the `κ`-intertwiners of G. Henniart and
B. Lemaire, *Formules de caractères pour l'induction automorphe*, J. reine angew. Math. 645
(2010), 2.6.
