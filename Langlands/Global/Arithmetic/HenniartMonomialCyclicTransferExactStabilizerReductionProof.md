# Proof of the reduction of the spaced monomial cyclic transfer

`Langlands.Global.henniartMonomialCyclicTransferExactStabilizerReduction` proves the
proposition `HenniartMonomialCyclicTransferExactStabilizerReductionStatement.{uK, uW, uP}`
(module `HenniartMonomialCyclicTransferExactStabilizerReductionStatement`) at arbitrary
independent levels `uK, uW, uP`. The three premises are used at the levels displayed in that
statement:

- `hProp : Harris.Proposition48AuxiliaryExactStabilizerSpacedStatement.{uK, uP}`, the
  one-place spaced form of Harris 1998, Proposition 4.8;
- `hLift : CyclicPrimeIsobaricLiftStatement.{0, 0, uP, uP}`, Arthur–Clozel 1989,
  Chapter III, Theorem 4.2(a);
- `hUnique : AssociatedRepresentationUniquenessStatement.{0, uW, uW, uP, uP}`, the uniqueness
  of the Weil side of Henniart 2000, §2.2.

The proof uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Implemented proof

Introduce the premises and the data of
`HenniartMonomialCyclicTransferExactStabilizerStatement`: the arithmetic class family `c`
with restriction law `h`, the number fields `F ⊆ E, D ⊆ L` and `F ⊆ D ⊆ Lg`, the prime
degree `[E : F]`, the relatively regular conjugate-inverse Hecke character `ξ` of `D`, the
cuspidal class `π` over `F` that is a weak automorphic induction of `ξ`, and the spaced
exact-stabilizer datum with normalized reciprocity. Below, `τ_D : W_{L/D} → C_D` is the
pointwise inverse of the transfer `transfer c D L`, so that `ξ ∘ τ_D` is the Library's
`reciprocityCharacter c D L ξ`. The proof distinguishes whether the image of `E` in `L` lies
in the image of `D`.

- If it does, `RelativeWeilGroup.monomialCyclicTransfer_of_forall_mem_range` (module
  `HenniartMonomialCyclicTransferContainedCase`) gives the conclusion from `hProp`. The
  restriction of `Ind_{W_{L/D}}^{W_{L/F}} (ξ ∘ τ_D)` to `W_{L/E}` is the direct sum of its
  Mackey constituents. Each constituent is the reciprocity induction from a conjugate field
  `σ⁻¹(D)` to `E` of the corresponding conjugate of `ξ`. Proposition 4.8, applied to the
  Mackey child of the problem `(F, D, Lg, ξ)` at the image of `E` in `Lg`, gives a cuspidal
  class `c₀` over `E` that is a weak automorphic induction of `ξ` from `D` to `E`. Its
  arithmetic pullbacks by the restrictions of the `σ` to `E` are weak automorphic
  inductions of the conjugate characters from the fields `σ⁻¹(D)` to `E`, and each is weakly
  associated with the corresponding constituent. The isobaric sum of these pullbacks is
  unitary, and it is a weak base change of `π` because `π` and the sum are weakly associated
  with the induced representation and with its restriction.
- If it does not, `RelativeWeilGroup.monomialCyclicTransfer_of_not_forall_mem_range` (module
  `HenniartMonomialCyclicTransferNonContainedCase`) gives the conclusion from `hLift` and
  `hUnique`. There is a single double coset `W_{L/D} \ W_{L/F} / W_{L/E}`, so the restriction
  is irreducible. By `hUnique` and the triviality on `W_{L/E}` of the norm-kernel character
  `η` of `E/F`, `π` is not isomorphic to its twist by `η ∘ det`. `hLift` then gives a
  unitary cuspidal weak base change of `π`. The association of the induced representation
  with `π` comes from the Library theorem `weakInductionAssociation`, and the base change is
  weakly associated with the restriction.

The modules named above and their supporting modules describe the two cases in detail:
`HenniartMonomialMackey`, `InducedReciprocityMackeyConjugate`,
`RelativeWeilTransferConjugation`, `HarrisProposition48ExactStabilizerMackeyChild`,
`RelativeWeilDirectSumAssociation`, `RelativeWeilBaseChangeAssociation`,
`WeakAutomorphicInductionUnitaryCentralCharacter` and `RestrictionTwistRigidity`.

## Sources

- M. Harris, *The local Langlands conjecture for `GL(n)` over a `p`-adic field, `n < p`*,
  Invent. Math. 134 (1998): Proposition 4.8 and its proof, printed pp. 201–203. Registered
  `harris-1998-local-langlands`.
- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
  Trace Formula* (1989): Chapter III, Theorem 4.2, pp. 202–203. Registered
  `arthur-clozel-1989-base-change`.
- G. Henniart, *Une preuve simple des conjectures de Langlands pour `GL(n)` sur un corps
  `p`-adique*, Invent. Math. 139 (2000): §2.2, pp. 443–444, for weak association and the
  uniqueness premise, and §3.4, p. 449, as context for the association of monomial
  inductions, which the proof takes from the Library theorem `weakInductionAssociation`.
  Registered `henniart-2000-simple-proof`.

The proof establishes the implication only; it proves none of the three premises.
