# Henniart's relative globalization from Harris's Proposition 4.8

The module `Langlands.Global.Arithmetic.HenniartGlobalizationProof` proves the theorem

```lean
theorem Langlands.Global.henniartGlobalization :
    HenniartGlobalizationStatement.{uK, uQ, uW, uP}
```

at independent universe parameters `uK`, `uQ`, `uW` and `uP`, with no hypotheses. Its
axioms are `propext`, `Classical.choice` and `Quot.sound`.

## The statement proved

`Langlands.Global.HenniartGlobalizationStatement`
(`Langlands/Global/Arithmetic/HenniartGlobalizationStatement.lean`) is the implication

```
Harris.Proposition48Statement.{uK, 0, 0, 0, uP} →
  RelativeGaloisGlobalization.{uK, uQ, uW, uP}
```

Its hypothesis is Harris (1998), Proposition 4.8, p. 201
(`Langlands/Global/Arithmetic/HarrisProposition48Statement.lean`), and its conclusion is the
Library's relative form of Henniart (2000), Théorème 3.1, p. 448: for every arithmetic class
family, every p-adic field `K` and every homomorphism `q` from the absolute Galois group of
`K` to a finite group, there are a finite Galois extension `E/F` of number fields, a finite
place `v` of `F` above `p` and a `ℚ_p`-algebra isomorphism `K ≅ F_v` after which every
unitary virtual class of `W_K` whose irreducible constituents factor through `q` is the
restriction of an element of the Weil image `weilImage F E c v` of the witnessed relative
pairs at `v`. The argument is Henniart (2000), §§3.3–3.7, pp. 449–451. The theorem keeps
Harris's proposition as the hypothesis of the statement; it does not prove that
proposition.

## Proof

The proof is one term. The module `Langlands.Global.Arithmetic.HenniartGlobalizationReduction`
proves `henniartGlobalization_reduction : HenniartGlobalizationReductionStatement.{uK, uQ, uW, uP}`,
the implication

```
LocalClassField.CommonClosureReciprocityExistence.{uK} →
  LocalInducedRestrictionStatement.{uW, 0} →
    AssociatedCentralCharacterStatement.{0, uW, uP} →
      AssociatedSupercuspidalInductionStatement.{0, uW, uP, uP} →
        LocalTransferReciprocityStatement.{0} →
          HenniartGlobalizationStatement.{uK, uQ, uW, uP}
```

That module carries out Henniart's construction: the paired-place configurations over a
common CM base field, the application of Harris's Proposition 4.8 to each generator of the
Brauer span, and the assembly of the generators into `RelativeGaloisGlobalization`. Its
Markdown page describes the argument.

`henniartGlobalization` applies `henniartGlobalization_reduction` to the Library proofs of its
five antecedents, each of which is a theorem without hypotheses that holds at every universe
level, here instantiated at the levels the reduction requires:

1. `Langlands.LocalClassField.commonClosureReciprocityExistence`
   (`Langlands/ClassFieldTheory/Local/CommonClosureExistenceProof.lean`) proves
   `CommonClosureReciprocityExistence` (`Langlands/ClassFieldTheory/Local/ReciprocitySystemStatement.lean`):
   every p-adic field has a geometrically normalized coherent system of local reciprocity
   maps on the finite intermediate extensions of a common algebraic closure.
2. `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.localInducedRestriction`
   (`Langlands/VirtualRepresentation/Global/RelativeWeilLocalRestrictionProof.lean`) proves
   `LocalInducedRestrictionStatement`
   (`Langlands/VirtualRepresentation/Global/RelativeWeilLocalRestrictionStatement.lean`):
   Tate (1979), (2.3.5) with (1.6.1), the local restriction formula for representations
   induced from relative Weil groups.
3. `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.associatedCentralCharacter`
   (`Langlands/Automorphic/AssociatedCentralCharacterProof.lean`) proves
   `AssociatedCentralCharacterStatement` (`Langlands/Automorphic/AssociatedCentralCharacterStatement.lean`):
   Henniart (2000), §2.2: if a representation `S` of the relative Weil group is weakly
   associated with the cuspidal class of a cuspidal realization `T`, then `T` has a unique
   central character `ω`, and `det S = ω ∘ τ_F`.
4. `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.associatedSupercuspidalInduction`
   (`Langlands/Automorphic/AssociatedSupercuspidalInductionProof.lean`) proves
   `AssociatedSupercuspidalInductionStatement` (`Langlands/Automorphic/AssociatedFactorStatement.lean`):
   Henniart (2000), Théorème 2.4: if an irreducible unitary representation of the relative
   Weil group is weakly associated with the cuspidal class of a cuspidal realization of
   unitary central character, then at every finite place each irreducible admissible local
   component of each spectral presentation is the normalized parabolic induction of
   unitarizable supercuspidal representations.
5. `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.localTransferReciprocity`
   (`Langlands/ClassFieldTheory/Global/LocalRelativeWeilTransferProof.lean`) proves
   `LocalTransferReciprocityStatement`
   (`Langlands/ClassFieldTheory/Global/LocalRelativeWeilTransferStatement.lean`):
   Tate (1979), (1.6.1): for a local map `ι : W_{F_z} → W_{E/F}` at a finite place `z`, the
   transfer of `ι` to `C_F` is inverse geometric local reciprocity at `z`.

No universe annotations are needed: Lean infers the levels `{uK}`, `{uW, 0}`,
`{0, uW, uP}`, `{0, uW, uP, uP}` and `{0}` of the five antecedents from the type of
`henniartGlobalization_reduction`.

## Related results

The Library has two further theorems concluding `HenniartGlobalizationStatement` from
hypotheses:

- `henniartGlobalization_of_inputs` in
  `Langlands.Global.Arithmetic.HenniartGlobalizationReduction` takes the same five inputs as
  separate hypotheses; `henniartGlobalization_reduction` is this theorem read as an
  implication, so the present proof goes through it.
- `henniartGlobalizationStatement_of_exactStabilizer` in
  `Langlands.Global.Arithmetic.HenniartGlobalizationExactStabilizerStatement` derives the
  statement from `HenniartGlobalizationExactStabilizerStatement`, through the exact-stabilizer
  form of Harris's proposition. The present proof does not use it.

## Sources

- G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur un corps
  p-adique*, Invent. Math. 139 (2000), 439–455 (`henniart-2000-simple-proof`): Théorème 3.1
  (§3.1), p. 448, and its proof in §§3.3–3.7, pp. 449–451.
- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field, n < p*,
  Invent. Math. 134 (1998), 177–210 (`harris-1998-local-langlands`): Proposition 4.8, p. 201.
- J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, part 2 (1979), 3–26
  (`tate-1979-number-theoretic-background`): (1.6.1) and (2.3.5).
