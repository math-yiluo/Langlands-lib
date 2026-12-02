# Proof of the reduction of the restricted exact-stabilizer singleton branch

Module `Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerMultiplicitySingletonReductionProof`.

## Theorems

`proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchReduction :
Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchReductionStatement.{uF, uV}`,
in the namespace `Langlands.Global.Harris`, proves the statement of
`Langlands/Global/Arithmetic/HarrisProposition48ExactStabilizerMultiplicitySingletonReductionStatement.lean`:

```
Proposition48InducedParameterRegularHighestWeightStatement.{uF} →
Proposition48MultiplicitySingletonDescentSelectionTCStatement.{uF, uV} →
  Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchStatement.{uF, uV}
```

The universe levels `uF` (the local-field universe of `Proposition48Problem`) and `uV` (the
carrier universe) are independent. The two premises are regular highest weight from the
induced complex-place parameters (interface 1) and the descent step with Harris's Theorem 1.2
with multiplicity (interface 2). The conclusion, stated in
`Langlands/Global/Arithmetic/HarrisProposition48MultiplicityStatement.lean`, is the restricted
exact-stabilizer singleton branch of the induction for Harris (1998), Proposition 4.8, under
condition (4.12). It has the same body as its totally complex form
`Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchTCStatement`; of their seven
premises, Theorem 1.2 with multiplicity, restricted B7
(`RestrictedCyclicWeakBaseChangeComplexPlaceStatement`) and the bridge
(`CuspidalComplexParameterBridgeTCStatement`) are common, and spectral rigidity, isobaric
invariance, cyclic stable descent (B1) and the restricted supercuspidal descent (B5r) are the
unrestricted forms here and the totally complex forms there.

The module also proves, in the namespace `Langlands.Automorphic.Unramified`,

```
theorem restrictedCyclicWeakBaseChangeSupercuspidalTC_of_restrictedCyclicWeakBaseChangeSupercuspidal
    (h : RestrictedCyclicWeakBaseChangeSupercuspidalStatement.{uF, uE, uV, uW}) :
    RestrictedCyclicWeakBaseChangeSupercuspidalTCStatement.{uF, uE, uV, uW}
```

(module `Langlands/Automorphic/Unramified/RestrictedCyclicWeakBaseChangeSupercuspidalStatement.lean`
states both): B5r implies its totally complex form. The two statements differ only in their
instances: the totally complex form assumes `[NumberField.IsTotallyComplex F]`, and B5r
assumes `[IsUnramifiedAtInfinitePlaces F E]`. Over a totally complex `F` every infinite place
`w` of `E` lies over a complex place of `F` (`NumberField.IsTotallyComplex.isComplex`), so `w`
is unramified over `F` by Mathlib's `NumberField.InfinitePlace.isUnramified_iff` (an infinite
place is unramified if it is real or lies over a complex place). This gives the instance, and
B5r applies to the same data.

## Proof

Assume the two interfaces and the seven premises of the general target: Theorem 1.2 with
multiplicity, `CuspidalSpectralRigidityStatement.{0, uV}`,
`Proposition48IsobaricInvarianceStatement.{uV}`, `CyclicStableDescentStatement.{0, 0, uV, uV}`,
`RestrictedCyclicWeakBaseChangeSupercuspidalStatement.{0, 0, uV, uV}`, restricted B7 and the
bridge. Apply the totally complex reduction
`proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchReductionTC` (module
`HarrisProposition48ExactStabilizerMultiplicitySingletonReductionTCProof`, which derives the
totally complex target from the two interfaces) to the two interfaces, and the resulting
totally complex target to

1. the same Theorem 1.2 with multiplicity;
2. the theorem `cuspidalSpectralRigidityTC`
   (`Langlands/Automorphic/Unramified/CuspidalSpectralRigidityTCProof.lean`), which proves
   `CuspidalSpectralRigidityTCStatement.{0, uV}`;
3. the theorem `proposition48IsobaricInvarianceTC`
   (`Langlands/Global/Arithmetic/HarrisProposition48IsobaricInvarianceTCProof.lean`), which
   proves `Proposition48IsobaricInvarianceTCStatement.{uV}`;
4. B1 TC (`CyclicStableDescentTCStatement.{0, 0, uV, uV}`), obtained from B1 by applying it
   to the same fields and data and forgetting the instance `[NumberField.IsTotallyComplex F]`
   (the two statements have the same body otherwise);
5. B5r TC, obtained from B5r by
   `restrictedCyclicWeakBaseChangeSupercuspidalTC_of_restrictedCyclicWeakBaseChangeSupercuspidal`;
6. the same restricted B7 and bridge.

The result is the body of the general target. The unrestricted spectral rigidity and isobaric
invariance premises are not used, and the bridge is passed on unchanged (the totally complex
reduction does not use it).

## Sources

- M. Harris, *The local Langlands conjecture for `GL(n)` over a `p`-adic field, `n < p`*,
  Invent. Math. 134 (1998), 177–210 (registered `harris-1998-local-langlands`):
  Proposition 4.8 and its proof (printed pp.201–203), the singleton case; the proof of
  Lemma 1.6 (printed pp.188–189); condition (4.12), in the proof of Lemma 4.7 (printed
  p.204).
- G. Henniart, *Sur la conjecture de Langlands locale pour `GL_n`*, J. Théor. Nombres
  Bordeaux 13 (2001), 167–187 (registered `henniart-2001-langlands-locale-gln-jtnb`): §5.5
  (Theorem 1.2 with multiplicity) and §§5.9–5.12 (printed pp.180–182), the descent step.
- Plan note, registered `operator-external-inputs-plan-2026-11-16`,
  `external-inputs-plan.tex`: Remark 4.2 (lines 859–894) and the singleton branch (lines
  908–912), for B5r and restricted B7.

The reduction of the general form to the totally complex one is derived: the base field of
the branch is a CM field, hence totally complex, so the unrestricted premises give the totally
complex ones as described above.
