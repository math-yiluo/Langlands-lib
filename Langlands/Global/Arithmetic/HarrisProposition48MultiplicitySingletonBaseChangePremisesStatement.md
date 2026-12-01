# The singleton branch with Theorem 1.2 with multiplicity from two base-change premises

Module `Langlands.Global.Arithmetic.HarrisProposition48MultiplicitySingletonBaseChangePremisesStatement`.
Two Prop-valued definitions; nothing is proved here.

The module concerns the singleton branch of the induction of Harris (1998),
Proposition 4.8, in the form of
`Langlands/Global/Arithmetic/HarrisProposition48MultiplicityStatement.lean`, which
applies Harris's Theorem 1.2 with multiplicity
(`Harris1998Theorem12CuspidalMultiplicityStatement`, after Henniart 2001, §5.5).
The singleton branch is the case of a prime cyclic step `Q.E ⊆ D ⊆ Q.L` with one
Mackey double coset; its descent is in Henniart (2001), §§5.8–5.12.

The route of the singleton targets uses two cyclic base-change theorems of Arthur
and Clozel that are not among the targets' own premises: the unitary isobaric base
change in prime cyclic degree (III.4.2(c)) and the strong base change of III.5.1,
through its consequence on supercuspidal support and archimedean parameters. The
two statements of this module make these theorems explicit hypotheses and keep the
singleton targets unchanged as conclusions.

## Statements

### `Proposition48MultiplicitySingletonBranchTCOfBaseChangePremisesStatement.{uF, uV}`

```
CyclicPrimeIsobaricBaseChangeTCStatement.{0, 0, uV, uV} →
CyclicStrongBaseChangeSupportStatement.{0, 0, 0, 0, uV, uV} →
  Proposition48MultiplicitySingletonBranchTCStatement.{uF, uV}
```

The premises:

- `CyclicPrimeIsobaricBaseChangeTCStatement`
  (`Langlands/Automorphic/Unramified/CyclicPrimeIsobaricBaseChangeTCStatement.lean`):
  over a totally complex number field `F` and a Galois extension `E/F` of prime
  degree, with compact adelic quotients, every unitary isobaric datum over `F` has a
  unique unitary isobaric datum over `E` that is its weak base change
  (Arthur–Clozel, III.4.2(c), for induction from unitary cuspidal data).
- `CyclicStrongBaseChangeSupportStatement`
  (`Langlands/Automorphic/Unramified/CyclicStrongBaseChangeSupportStatement.lean`):
  for a cyclic extension of prime degree, weak base change of isobaric data is
  compatible with supercuspidal support at nonsplit and split finite places and
  with archimedean parameters above complex and real places (its four conjuncts). It
  is the consequence of Arthur–Clozel, III.5.1, on support and parameters, stated
  in the Library's vocabulary; its own Markdown describes how it differs from a
  verbatim transcription.

The conclusion is the totally complex singleton target of
`HarrisProposition48MultiplicityStatement.lean`, unchanged: given Theorem 1.2 with
multiplicity, the totally complex spectral rigidity, the totally complex isobaric
invariance and the totally complex cyclic stable descent (Arthur–Clozel, Lemma
III.6.3), a problem `Q` with valid auxiliary data and spaced character, a prime
cyclic step `D` with one Mackey class, and for every `a` an actual child `R`
(`Q.IsAuxiliaryMackeyChild D a R`) at the parent parity with an untwisted solution,
`Q` has a solution (`Q.HasSolution`).

The universe parameters `0, 0` of the first premise are those of `Q.E` and `D`,
fields in `Type`, and `uV` is the carrier universe of the target. The second
premise is taken at the instantiation `{uF, max uF uE, uF, uE, uV, uW}` of
`CyclicWeakBaseChangeComplexPlaceReductionTCStatement`
(`Langlands/Automorphic/Unramified/StrongBaseChangeSupportReductionStatement.lean`)
with `uF = uE = 0` and `uV = uW = uV`.

### `Proposition48MultiplicitySingletonBranchOfBaseChangePremisesStatement.{uF, uV}`

```
CyclicPrimeIsobaricBaseChangeTCStatement.{0, 0, uV, uV} →
CyclicStrongBaseChangeSupportStatement.{0, 0, 0, 0, uV, uV} →
  Proposition48MultiplicitySingletonBranchStatement.{uF, uV}
```

The same two premises, with the unrestricted singleton target of
`HarrisProposition48MultiplicityStatement.lean`, unchanged, as conclusion. The two
targets have the same body; only their foundational premises differ.

## How the statements arise

The module `Langlands.Global.Arithmetic.HarrisProposition48MultiplicitySingletonReductionStatement`
states the singleton targets from seven named inputs
(`Proposition48MultiplicitySingletonBranchTCReductionStatement`) and the passage
from the totally complex target to the unrestricted one
(`Proposition48MultiplicitySingletonBranchOfTCStatement`); its Markdown gives the
route of the descent. Two of those seven inputs are base-change statements of
Arthur and Clozel:

- the third input is `CyclicPrimeIsobaricBaseChangeTCStatement.{0, 0, uV, uV}`,
  the first premise here;
- the fourth input is `CyclicWeakBaseChangeComplexPlaceTCStatement.{0, 0, uV, uV}`,
  the totally complex compatibility of cyclic weak base change and weak induction
  at complex places. The theorem `cyclicWeakBaseChangeComplexPlaceReductionTC`
  (`Langlands/Automorphic/Unramified/CyclicWeakBaseChangeComplexPlaceReductionProof.lean`)
  derives it from `CyclicStrongBaseChangeSupportStatement` at the instantiation
  above, the second premise here.

The other five inputs of the reduction are the descent selection
(`Proposition48MultiplicitySingletonDescentSelectionTCStatement`), the restricted
supercuspidal descent of cyclic weak base change
(`RestrictedCyclicWeakBaseChangeSupercuspidalTCStatement`), the comparison of
complex-place parameters of an isobaric sum with those of its Hecke characters
(`IsobaricHeckeComplexPlaceParameterTCStatement`), the complex-place parameters of a
child solution (`Proposition48AuxiliaryChildComplexParametersStatement`) and the
regular highest weight of a class with induced parameters
(`Proposition48InducedParameterRegularHighestWeightStatement`). They are not
hypotheses here. So the totally complex statement follows from the reduction
statement and these five, with the first premise as the third input and
`cyclicWeakBaseChangeComplexPlaceReductionTC` applied to the second premise as the
fourth. The unrestricted statement then follows from the totally complex one and
`Proposition48MultiplicitySingletonBranchOfTCStatement`. This file proves none of
these statements.

## Sources

- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field,
  n < p*, Invent. Math. 134 (1998): Proposition 4.8 and its proof (printed
  pp. 201–203), for the singleton branch.
- G. Henniart, *Sur la conjecture de Langlands locale pour GL_n*, J. Théor.
  Nombres Bordeaux 13 (2001), §§5.8–5.12 (printed pp. 180–182): the descent and
  the archimedean parameters of the descents, with Theorem 1.2 with multiplicity
  (§5.5).
- J. Arthur and L. Clozel, *Simple algebras, base change, and the advanced theory
  of the trace formula*, Ann. of Math. Stud. 120 (1989): Chapter III, Definition 4.1
  and Theorem 4.2(c) (printed p. 202), and Theorem 5.1 (printed pp. 212–213),
  through the two premise statements and their Markdown.
