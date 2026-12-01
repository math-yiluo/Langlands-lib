# Monomial cyclic transfer when the cyclic field is not inside the inducing field

Module `Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferNonContainedCase`, namespace
`Langlands.ClassFieldTheory.Global.RelativeWeilGroup`.

Throughout, `F ⊆ E, D ⊆ L` are number fields in `Type` with `E/F` and `L/F` Galois, `c` is a
class family with restriction law `h`, and `W_{L/E}`, `W_{L/D}` are viewed in `W_{L/F}`
through `restrictionInclusion`. The hypothesis `hnot` says that the image of `E` in `L` is
not contained in the image of `D`. For an intermediate field `X` of `L/F`, `τ_X : W_{L/X} → C_X`
is the pointwise inverse of the transfer `transfer c X L`, so that for a Hecke character `ξ`
of `X` the character `ξ ∘ τ_X` is the Library's `reciprocityCharacter c X L ξ`.

## Results

- `exists_mul_eq_of_not_forall_mem_range`: if `[E : F]` is prime and `hnot` holds, every
  `g ∈ W_{L/F}` is a product `a b` with `a ∈ W_{L/D}` and `b ∈ W_{L/E}`.
- `directSumConstFinOneEquiv`: a direct sum over `Fin 1` of a constant family is equivalent
  to its summand (`DirectSum.lid`).
- `monomialCyclicTransfer_of_not_forall_mem_range`: assume
  `CyclicPrimeIsobaricLiftStatement.{0, 0, uP, uP}` (Arthur–Clozel 1989, III.4.2(a)),
  `AssociatedRepresentationUniquenessStatement.{0, uW, uW, uP, uP}` (the Weil-side uniqueness
  of Henniart 2000, §2.2), that `c` is arithmetic,
  that `F` and `D` are CM, that `AdeleQuotient F` and `AdeleQuotient E` are compact, and
  that `[E : F]` is prime. Let `ξ` be a relatively regular conjugate-inverse Hecke character
  of `D` and `π` a cuspidal class over `F` that is a weak automorphic induction of `ξ`. If
  `hnot` holds, then the conclusion of `HenniartMonomialCyclicTransferExactStabilizerStatement`
  holds for these data: there are `k`, cuspidal classes `πE i` over `E` and irreducible
  unitary representations `A i` of `W_{L/E}` weakly associated with them, whose direct sum is
  the restriction of `Ind_{W_{L/D}}^{W_{L/F}} (ξ ∘ τ_D)` to `W_{L/E}`, and the isobaric data of
  the `πE i` are unitary and a weak base change of `π`. Here `k = 1`.

The spaced exact-stabilizer datum of the target statement is not used in this case.

## Proof of the product decomposition

The subgroup `W_{L/E}` is the preimage of `Gal(L/E)` in `W_{L/F}`, so it is normal of index
`[E : F]`. The index of `W_{L/D} ⊔ W_{L/E}` divides this prime. If it is one, the join is
`W_{L/F}`, and since `W_{L/E}` is normal the join is the product set (`Subgroup.mul_normal`).
Otherwise `W_{L/D} ≤ W_{L/E}`, so every automorphism of `L` over `D` fixes `E`, and Galois
theory for `L/D` puts `E` inside `D`, contradicting `hnot`.

## Proof of the transfer

1. `exists_mackey_reciprocity_decomposition` (module `HenniartMonomialMackey`) writes the
   restriction of `I = Ind_{W_{L/D}}^{W_{L/F}} (ξ ∘ τ_D)` to `W_{L/E}` as the direct sum of
   irreducible unitary Mackey constituents indexed by `Fin k` in bijection with the double
   cosets `W_{L/D} \ W_{L/F} / W_{L/E}`. A conjugate-inverse character is unitary
   (`isUnitary_of_isConjugateInverse`). By the product decomposition there is one double
   coset, so `k = 1` and the restriction of `I` is the irreducible constituent `A 0`.
2. Because `E/F` is cyclic of prime degree, `cyclicNormKernelCharacter` gives a Hecke
   character `η` of `F` of order `[E : F]` whose kernel is the norm group of `E`. Its
   reciprocity character `χ = η ∘ τ_F` on `W_{L/F}` is trivial on `W_{L/E}` by the norm
   compatibility of the transfer (`transferNormCompatibility`). It is nontrivial because the
   transfer `W_{L/F} → C_F` is surjective for an arithmetic class family
   (`relativeWeilTransferReciprocity`) and `η ≠ 1`.
3. The Library theorem `weakInductionAssociation` makes `I` weakly associated with `π`. If `π` were isomorphic to
   its twist by `η ∘ det`, `classTwistAssociation` would make `I ⊗ χ` weakly associated with
   `π` as well. Both are irreducible, hence semisimple, and the uniqueness premise would make
   them equivalent. Then `eq_one_of_equiv_twist_of_isIrreducible_restrict` (module
   `RestrictionTwistRigidity`), applied to the irreducible restriction of `I` to `W_{L/E}`,
   gives `χ = 1`, a contradiction.
4. A representative `S` of `π` has unitary central character
   (`hasUnitaryCentralCharacter_of_isWeakAutomorphicInductionOf`, module
   `WeakAutomorphicInductionUnitaryCentralCharacter`). The lift premise then gives a cuspidal
   class `d` over `E` whose isobaric datum is unitary and a weak base change of `π`.
5. Take `πE 0 = d` and `A 0` the constituent. The association of `I` with `π`, as isobaric
   data, and the weak base change give an association of the restriction of `I` with `d`
   (`IsWeaklyAssociatedIsobaric.restrict_of_weakBaseChange`, module
   `RelativeWeilBaseChangeAssociation`, with the Library's `localRelativeWeilMapTower`).
   Transport along the equivalence with `A 0` gives the association of `A 0` with `d`.

## Source

The cyclic step in this case is the module's own derivation from the two hypotheses of
`monomialCyclicTransfer_of_not_forall_mem_range`: the uniqueness of the Weil-side
representation weakly associated with a cuspidal class, from G. Henniart, *Une preuve simple
des conjectures de Langlands pour `GL(n)` sur un corps `p`-adique*, Invent. Math. 139 (2000),
§2.2, p. 444 (`AssociatedRepresentationUniquenessStatement`), and the cyclic base change of
J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula* (1989), Chapter III, Theorem 4.2(a) (`CyclicPrimeIsobaricLiftStatement`). The two
are combined through a twist comparison and a restriction comparison. The twist comparison
uses `classTwistAssociation`, the uniqueness hypothesis and Schur's lemma for the
irreducible restriction (`eq_one_of_equiv_twist_of_isIrreducible_restrict`) to exclude a
self-twist of `π` by the norm-kernel character. The restriction comparison
(`IsWeaklyAssociatedIsobaric.restrict_of_weakBaseChange`) rests on the residue-degree
prescription for weak base change in Arthur–Clozel, Chapter III, Definition 1.1, and it
associates the lift with the restriction.

The association of the monomial weak induction `π` with the induced representation `I` is
the Library theorem `weakInductionAssociation`, not a hypothesis. Henniart 2000, §3.4,
p. 449, is the context for this monomial association.
