# The spaced monomial cyclic transfer from Proposition 4.8, restricted III.4.2(a) and uniqueness

This module states one implication and proves nothing.

`Langlands.Global.HenniartMonomialCyclicTransferRestrictedCyclicReductionStatement.{uK, uW, uP}`
is the proposition

```lean
Harris.Proposition48AuxiliaryExactStabilizerSpacedStatement.{uK, uP} →
Langlands.Automorphic.Unramified.RestrictedCyclicPrimeIsobaricLiftStatement.{0, 0, uP, uP} →
Langlands.ClassFieldTheory.Global.RelativeWeilGroup.AssociatedRepresentationUniquenessStatement.{0, uW, uW, uP, uP} →
HenniartMonomialCyclicTransferExactStabilizerStatement.{uK, uW, uP}
```

It is `HenniartMonomialCyclicTransferExactStabilizerReductionStatement` (module
`HenniartMonomialCyclicTransferExactStabilizerReductionStatement`) with its second
premise, Arthur–Clozel III.4.2(a) (`CyclicPrimeIsobaricLiftStatement`), replaced by the
restricted form `RestrictedCyclicPrimeIsobaricLiftStatement`. The first and third premises
and the conclusion are those of that statement, at the same universe levels. The
unrestricted III.4.2(a) implies the restricted one
(`Langlands.Automorphic.Unramified.restrictedCyclicPrimeIsobaricLift_of_cyclicPrimeIsobaricLift`).

Its conclusion is the cyclic transfer of monomial associations for Hecke characters that
carry the spaced exact-stabilizer datum of Harris 1998, Proposition 4.8
(`HenniartMonomialCyclicTransferExactStabilizerStatement`, module
`HenniartMonomialCyclicTransferExactStabilizerStatement`).

## The three premises

1. `Harris.Proposition48AuxiliaryExactStabilizerSpacedStatement` (module
   `HarrisProposition48AuxiliaryExactStabilizerSpacedStatement`): Harris 1998,
   Proposition 4.8, for the problems of its induction that satisfy the hypotheses at the
   auxiliary place only, with Harris's condition (4.12) on the auxiliary character, even real
   degree and weights at distance at least two. Its conclusion `HasSolution` gives a cuspidal
   class over the base field that is a weak automorphic induction of the inducing
   character, regular algebraic, conjugate self-dual and supercuspidal at the auxiliary
   place.
2. `Langlands.Automorphic.Unramified.RestrictedCyclicPrimeIsobaricLiftStatement` (module
   `RestrictedCyclicPrimeIsobaricLiftStatement`): Arthur–Clozel 1989, Chapter III,
   Theorem 4.2(a), existence only, restricted. For CM fields `F ⊆ E` with `E/F` Galois of
   prime degree, a character `η` of `F` with norm kernel `E`, a finite place `v` of `F`
   different from its complex conjugate, and a cuspidal `S` over `F` with unitary central
   character, supercuspidal at `v` and at the conjugate place, not isomorphic to
   `S ⊗ (η ∘ det)`, and a weak automorphic induction of a unitary Hecke character of a
   number field over `F`: some cuspidal class over `E`, whose isobaric datum is unitary, is
   a weak base change of `S`.
3. `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.AssociatedRepresentationUniquenessStatement`
   (module `AssociatedUniquenessStatement`): Henniart 2000, §2.2, uniqueness of the Weil
   side. Two semisimple representations of a relative Weil group `W_{E/F}` that are weakly
   associated with the same cuspidal class are equivalent.

No other premise is assumed.

## How the premises enter

The statement concerns a prime cyclic step `E/F` of CM fields inside a Galois extension `L`
of `F`, a Hecke character `ξ` of a CM field `D ⊆ L` with the spaced exact-stabilizer datum
for `F ⊆ D ⊆ Lg`, and a cuspidal class `π` over `F` that is a weak automorphic induction of
`ξ`. The relative Weil group `W_{L/E}` is a normal subgroup of prime index of `W_{L/F}`. The
intended argument distinguishes whether `E` lies in `D` inside `L`.

- If `E` lies in `D`, the restriction of `Ind_{W_{L/D}}^{W_{L/F}} (ξ ∘ τ_D)` to `W_{L/E}` is
  the direct sum of `[E : F]` Mackey constituents. Each is the reciprocity induction of a
  character of a Mackey child of Harris's induction over `E`. Premise 1 gives each child a
  cuspidal class weakly induced from its character, as in Harris's proof (pp. 201–203).
  Premise 2 is not used.
- If `E` does not lie in `D`, the restriction is irreducible. Let `η` be a character of `F`
  with norm kernel `E`. If `π` were isomorphic to `π ⊗ (η ∘ det)`, the representation
  `Ind_{W_{L/D}}^{W_{L/F}} (ξ ∘ τ_D)` and its twist by `η ∘ τ_F` would both be weakly
  associated with `π`. Premise 3 would make them equivalent. Since `η ∘ τ_F` is trivial on
  `W_{L/E}` but not on `W_{L/F}`, an intertwiner would then commute with `W_{L/E}` without
  being scalar, which contradicts irreducibility. Premise 2 then gives the weak base change
  of `π`, once its further hypotheses are checked:
  - the place is the auxiliary place `Ps.v` of the datum. The datum defines a one-place
    exact-stabilizer valid spaced problem with fields `F ⊆ D ⊆ Lg` and character `ξ`;
    premise 1 gives a solution `c`, a weak automorphic induction of `ξ` that is conjugate
    self-dual and supercuspidal at `Ps.v`. As weak automorphic inductions of one character,
    `π` and `c` have the same Euler polynomials at almost all places, so `π = c` by
    cuspidal spectral rigidity
    (`Langlands.Automorphic.CuspidalOperatorRealization.IsoClass.eq_of_sameEulerPolynomials`).
    Hence `π` is supercuspidal at `Ps.v`, and at the conjugate place by conjugate
    self-duality (`Harris.conjugateSelfDualSupercuspidalConjPlace`); `Ps.v` lies above a
    prime that splits in the imaginary quadratic field of the datum, so it differs from its
    conjugate (`Harris.splitPlaceNeConjPlace`);
  - `ξ` is unitary because it is conjugate inverse
    (`HeckeConjugateInverse.isUnitary_of_isConjugateInverse`), and `π` then has unitary
    central character;
  - `π` is a weak automorphic induction of `ξ`, and `F`, `E` are CM fields, by the
    hypotheses of the conclusion.

  The page of `RestrictedCyclicPrimeIsobaricLiftStatement` describes what is and is not
  known about `π` there, and what the induction of Proposition 4.8 does not supply.

## Universe levels

The premises and the conclusion are at the levels of
`HenniartMonomialCyclicTransferExactStabilizerReductionStatement`: premise 1 at
`{uK, uP}`, premise 2 at `{0, 0, uP, uP}` (the number fields lie in `Type`, and the weak base
change it provides is `IsobaricData.IsWeakBaseChangeOf.{0, 0, uP, uP}`, the relation of the
conclusion; the weak automorphic induction in its hypothesis 5 is then
`IsWeakAutomorphicInductionOf.{0, 0, uP}`, the relation of the hypothesis on `π`), and
premise 3 at `{0, uW, uW, uP, uP}`. The page of that statement explains each choice.

## Sources

- M. Harris, *The local Langlands conjecture for `GL(n)` over a `p`-adic field, `n < p`*,
  Invent. Math. 134 (1998): Proposition 4.8, printed p. 201; its proof, pp. 201–203;
  condition (4.12) in the proof of Lemma 4.7, p. 204. Registered `harris-1998-local-langlands`,
  SHA-256 `7934239ea37d0b91f741ae70c2ac157fe5d619cda4dd992ac24e39ae460c375b`.
  [Registered original](../../../notes/henniart/sources.md#ha98)
- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
  Trace Formula* (1989): Chapter III, Definition 4.1 and Theorem 4.2, pp. 202–203.
  Registered `arthur-clozel-1989-base-change`, SHA-256
  `c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
  [Restricted form](../../Automorphic/Unramified/RestrictedCyclicPrimeIsobaricLiftStatement.md)
- G. Henniart, *Une preuve simple des conjectures de Langlands pour `GL(n)` sur un corps
  `p`-adique*, Invent. Math. 139 (2000): §2.2, pp. 443–444, and §3.4, p. 449. Registered
  `henniart-2000-simple-proof`, SHA-256
  `be283c3e8187f1eed365537c72379c3e06e7791756954c2ac783c6beea2979de`.
  [Registered original](../../../notes/henniart/sources.md#h00)

The statement is an implication between statements of these sources assembled for the
Library's route to Henniart's globalization; it is not a statement of the papers.
