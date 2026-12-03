# Proof of Henniart's Corollaire 2.4

Module `Langlands.Automorphic.AssociatedCuspidalFactorProof`.

`Langlands.ClassFieldTheory.Global.RelativeWeilGroup.associatedCuspidalFactor` proves
`Langlands.ClassFieldTheory.Global.RelativeWeilGroup.AssociatedCuspidalFactorStatement.{u, uV, uP, uQ, uE}`
(module `Langlands.Automorphic.AssociatedFactorStatement`) at all five independent
universe levels.
[Target statement](AssociatedFactorStatement.md)

## Statement proved

Let `c` be an arithmetic class family (`IsArithmeticClassFamily c`), `E/F` a Galois
extension of number fields with `[CompactSpace (AdeleQuotient F)]`, and `ψ` a unitary
additive character of the adeles of `F` that is trivial on `F`. Let `S`, `S'` be
finite-dimensional complex representations of the relative Weil group
`RelativeWeilGroup c F E` that are irreducible and unitary. Let `T`, `T'` be actual
cuspidal realizations with unitary central characters (`HasUnitaryCentralCharacter`),
such that `S`, `S'` are weakly associated (`IsWeaklyAssociatedClass`) with the classes
`T.isoClass`, `T'.isoClass`. Let `P`, `P'` be spectral presentations of `T`, `T'`, and
`v` a finite place of `F` at which the local components `Π_v`, `Π'_v` of `P`, `P'` are
irreducible and admissible. Let `w` be a place of `E` above `v`, `e` a reciprocity
candidate for the resulting local tower, `ι` a map with `IsLocalRelativeWeilMap v w.1 e ι`,
and `ψ_v` a nontrivial character with `IsCanonicalFiniteAdditiveComponent ψ v ψ_v`. Then
`IsPairFactorMatch (padicField v) ψ_v Π_v Π'_v (localPairClass S ι) (localPairClass S' ι)
(localPairClass S.dual ι) (localPairClass S'.dual ι)` gives the three equalities below,
where `S_v = S ∘ ι` and `S'_v = S' ∘ ι`.

- `L(Π_v × Π'_v) = L(S_v ⊗ S'_v)`.
- `L(Π_v^∨ × Π'^∨_v) = L(S_v^∨ ⊗ S'^∨_v)` for all smooth dual classes of `Π_v`, `Π'_v`.
- `ε(Π_v × Π'_v, ψ_v) = ε(S_v ⊗ S'_v, ψ_v)` for every local-constant system.

Each equality includes the existence of a self-dual Haar measure for `ψ_v` and the
factor match for every such measure.

## Source

G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur un corps
p-adique*, Invent. Math. 139 (2000), 439–455. See §2.4 on printed p. 445 for the
Théorème, the deduction of temperedness, and the Corollaire (registered
`henniart-2000-simple-proof`, SHA-256
`be283c3e8187f1eed365537c72379c3e06e7791756954c2ac783c6beea2979de`). The formal proof
follows Henniart's deduction from Théorème 2.4 and Corollaire 2.3.

## Proof

The proof applies the reduction to the two global results.

```lean
associatedCuspidalFactor_of_supercuspidalInduction_of_tempered
  associatedSupercuspidalInduction.{u, uV, uP, uQ}
  associatedTemperedFactor.{u, uV, uP, uQ, uE}
```

1. **Théorème 2.4.**
   `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.associatedSupercuspidalInduction`
   (module `Langlands.Automorphic.AssociatedSupercuspidalInductionProof`) proves
   `AssociatedSupercuspidalInductionStatement.{u, uV, uP, uQ}`. For irreducible
   unitary `S` weakly associated with the class of `T` of unitary central character,
   every irreducible admissible local component of every presentation of `T` at a
   finite place is equivalent to a normalized product induction
   `normalizedProductInduced B σ` of unitarizable supercuspidal representations, for
   the canonical topological data of `padicField v`.
   [Théorème 2.4](AssociatedSupercuspidalInductionProof.md)
2. **Corollaire 2.3.**
   `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.associatedTemperedFactor`
   (module `Langlands.Automorphic.AssociatedTemperedFactorProof`) proves
   `AssociatedTemperedFactorStatement.{u, uV, uP, uQ, uE}`. It gives the three
   equalities when the actions of `Π_v`, `Π'_v` are tempered and the Weil-side
   restrictions `localComponent S ι`, `localComponent S' ι` are unitary.
   [Corollaire 2.3](AssociatedTemperedFactorProof.md)
3. **The deduction.**
   `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.associatedCuspidalFactor_of_supercuspidalInduction_of_tempered`
   (module `Langlands.Automorphic.AssociatedCuspidalFactorReduction`) derives the target
   from steps 1 and 2. It introduces every hypothesis of the target and applies step 1
   to `(S, T, P, v)` and to `(S', T', P', v)`. Each resulting equivalence with a
   normalized product induction of unitarizable supercuspidal blocks gives temperedness
   of the local action by
   `Langlands.Classification.isTempered_of_equiv_unitarizableSupercuspidalProduct`
   (module `Langlands.Representation.Classification.UnitarySupercuspidalInductionTempered`),
   with the ranks `r + 1` and `t + 1` positive and the canonical topology of
   `padicField v` installed as in the statement of step 2.
   `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.localComponent_isUnitary`
   (module `Langlands.LocalFactor.UnitaryArithmeticPair`) gives unitarity of
   `localComponent S ι` and `localComponent S' ι` from the unitarity of `S`, `S'`.
   Step 2 at the same presentations, place, local map and additive character is then
   the requested `IsPairFactorMatch`.
   [Deduction](AssociatedCuspidalFactorReduction.md)

Irreducibility of `S`, `S'` and unitarity of the central characters of `T`, `T'` are
used only through step 1.

## Universes

The five universe levels of the target are those of the number fields (`u`), the
carriers of `S`, `S'` (`uV`), the presentation witnessing weak association (`uP`), the
compared presentations `P`, `P'` (`uQ`) and the local-constant systems (`uE`). Step 1
is polymorphic in the first four levels. Steps 2 and 3 are polymorphic in all five.

## Theorems used

- `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.associatedCuspidalFactor_of_supercuspidalInduction_of_tempered`
- `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.associatedSupercuspidalInduction`
- `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.associatedTemperedFactor`

Step 3 uses the following two theorems.

- `Langlands.Classification.isTempered_of_equiv_unitarizableSupercuspidalProduct`
- `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.localComponent_isUnitary`

Both global inputs use the gamma comparison of Théorème 2.3. Théorème 2.4 uses
`associatedGamma` from `Langlands.Automorphic.AssociatedGammaProof` before applying
the local rigidity argument of Appendix A. Corollaire 2.3 uses the comparison via
`associatedGamma_of_inputs` from `Langlands.Automorphic.AssociatedGammaFinal` and
then separates the L and epsilon factors.

The theorem `associatedCuspidalFactor` uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.
