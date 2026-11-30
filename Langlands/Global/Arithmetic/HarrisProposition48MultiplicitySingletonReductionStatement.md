# Named-input reduction of the singleton branch with Theorem 1.2 with multiplicity

Module `Langlands.Global.Arithmetic.HarrisProposition48MultiplicitySingletonReductionStatement`.
Two Prop-valued definitions; nothing is proved here.

The module concerns the singleton branch of the induction of Harris (1998),
Proposition 4.8, in the form of
`Langlands/Global/Arithmetic/HarrisProposition48MultiplicityStatement.lean`, which
applies Harris's Theorem 1.2 with multiplicity
(`Harris1998Theorem12CuspidalMultiplicityStatement`, after Henniart 2001, §5.5) to
problems whose character is spaced (`Q.IsSpaced`: even real degree and weights at
distance at least `2`). The singleton branch is the case of a prime cyclic step
`Q.E ⊆ D ⊆ Q.L` with one Mackey double coset; its descent is in Henniart (2001),
§§5.8–5.12.

## Statements

### `Proposition48MultiplicitySingletonBranchTCReductionStatement.{uF, uV}`

```
Proposition48MultiplicitySingletonDescentSelectionTCStatement.{uF, uV} →
RestrictedCyclicWeakBaseChangeSupercuspidalTCStatement.{0, 0, uV, uV} →
CyclicPrimeIsobaricBaseChangeTCStatement.{0, 0, uV, uV} →
CyclicWeakBaseChangeComplexPlaceTCStatement.{0, 0, uV, uV} →
IsobaricHeckeComplexPlaceParameterTCStatement.{0, uV} →
Proposition48AuxiliaryChildComplexParametersStatement.{uF, uV} →
Proposition48InducedParameterRegularHighestWeightStatement.{uF} →
  Proposition48MultiplicitySingletonBranchTCStatement.{uF, uV}
```

The conclusion is the totally complex singleton target of
`HarrisProposition48MultiplicityStatement.lean`, unchanged: given Theorem 1.2 with
multiplicity, the totally complex spectral rigidity, the totally complex isobaric
invariance and the totally complex cyclic stable descent (Arthur–Clozel, Lemma
III.6.3), a problem `Q` with valid auxiliary data and spaced character, a prime
cyclic step `D` with one Mackey class, and for every `a` an actual child `R`
(`Q.IsAuxiliaryMackeyChild D a R`) at the parent parity with an untwisted solution,
`Q` has a solution (`Q.HasSolution`: a cuspidal class over `Q.E` that is a weak
automorphic induction of `Q.ξ`, regular algebraic, conjugate self-dual and
supercuspidal at the auxiliary place `Q.Ps.v`).

The seven inputs:

- `Proposition48MultiplicitySingletonDescentSelectionTCStatement`
  (`HarrisProposition48MultiplicityStatement.lean`): the descent step. A stable,
  conjugate self-dual Mackey constituent `S` of rank `r + 1 ≥ 2` over `D` with
  unitary central character, all of whose weak descents to `Q.E` have regular
  highest weight and a supercuspidal component at `Q.Ps.v`, has a weak descent
  that is a weak automorphic induction of `Q.ξ` (Henniart 2001, §§5.9–5.12).
- `RestrictedCyclicWeakBaseChangeSupercuspidalTCStatement`
  (`Langlands/Automorphic/Unramified/RestrictedCyclicWeakBaseChangeSupercuspidalStatement.lean`):
  over a totally complex base, for a cyclic extension of prime degree, a cuspidal
  realization whose weak base change has one presentation supercuspidal at the
  unique places above two distinct places `v` and `v'` has a supercuspidal
  component at `v`.
- `CyclicPrimeIsobaricBaseChangeTCStatement`
  (`Langlands/Automorphic/Unramified/CyclicPrimeIsobaricBaseChangeTCStatement.lean`),
  `CyclicWeakBaseChangeComplexPlaceTCStatement`
  (`Langlands/Automorphic/Unramified/CyclicWeakBaseChangeComplexPlaceStatement.lean`)
  and `IsobaricHeckeComplexPlaceParameterTCStatement`
  (`Langlands/Global/Arithmetic/HarrisProposition48ChildComplexParametersStatement.lean`):
  the totally complex unitary isobaric base change in prime cyclic degree, the
  totally complex complex-place compatibility of cyclic weak base change and weak
  induction (Arthur–Clozel, III.5.1), and the comparison of the complex-place
  parameters of an isobaric sum with those of its Hecke characters. They are the
  premises of the next statement except its fourth, Euler constituent recovery,
  which is the third conjunct of the totally complex spectral rigidity premise of
  the target. The complex-place compatibility is also used directly, for the
  descents (its first clause).
- `Proposition48AuxiliaryChildComplexParametersStatement` (same file): a cuspidal
  realization with unitary central character that weakly induces the character of
  a one-place problem `R` valid at some parity has the complex-place parameters of
  the representation induced from `R.ξ` (`R.HasInducedComplexPlaceParameters`).
- `Proposition48InducedParameterRegularHighestWeightStatement`
  (`Langlands/Global/Arithmetic/HarrisProposition48RegularHighestWeightStatement.lean`):
  for `Q` with `ξ` algebraic after the parity twist, relatively spaced and
  conjugate inverse, every cuspidal class over `Q.E` with the complex-place
  parameters induced from `Q.ξ` has regular highest weight.

The universe parameters `0, 0` are those of `Q.E` and `D`, which are fields in
`Type`; `uV` is the carrier universe of the target. The descent selection and the
child parameters keep the problem universe `uF` of the target.

### `Proposition48MultiplicitySingletonBranchOfTCStatement.{uF, uV}`

```
Proposition48MultiplicitySingletonBranchTCStatement.{uF, uV} →
  Proposition48MultiplicitySingletonBranchStatement.{uF, uV}
```

The totally complex singleton target implies the unrestricted one. The two have
the same body; only their foundational premises differ.

## Route of the totally complex reduction

Fix the premises and data of the target. The step `D` is Galois and cyclic of
prime degree over `Q.E` (`Q.IsPrimeCyclicStep D`), and `Q.L` is the normal
closure of `Q.E'/Q.E` (from `Q.IsAuxiliaryValid`).

1. **The child at the identity coset.** Take the supplied child for `a = 1`:
   `R`, `ν`, `χs`, `r` and `S, T` over `R.E`. The theorem
   `proposition48SingletonChildNormalization`
   (`HarrisProposition48SingletonChildProof.lean`) gives
   `[R.E' : R.E] = [Q.E' : Q.E]`, `ν = 1`, `S.isoClass = T.isoClass` and that
   `S.isoClass` is a solution of `R`: a weak automorphic induction of `R.ξ`,
   regular algebraic, conjugate self-dual and supercuspidal at `R.Ps.v`.
2. **Transport to `D`.** Unpacking `Q.IsAuxiliaryMackeyChild D 1 R` gives the
   field isomorphisms `e : R.E ≃+* D` and `e' : R.E' ≃+* Q.mackeyField D 1`
   identifying `R.ξ` with the Mackey character of `1`, and the comparison of the
   auxiliary places. Put `Π = S.arithmeticComap e.symm`, a cuspidal realization
   over `D`; transport the CM structure of `R.E` to `D`. The first clause of
   `proposition48MackeyChildTransport`
   (`HarrisProposition48MackeyChildTransportProof.lean`) makes `Π` a Mackey
   constituent of `1`. `arithmeticComapConjugateSelfDual` and
   `arithmeticComapSupercuspidalComponent`
   (`Langlands/Automorphic/ArithmeticComapConjugateSelfDualProof.lean`,
   `Langlands/Automorphic/ArithmeticComapSupercuspidalComponentProof.lean`) make `Π` conjugate
   self-dual and supercuspidal at the place `w` of `D` above `Q.Ps.v`.
3. **Hypotheses of the descent step.** `proposition48SingletonMackeyGaloisStableTC`
   (`HarrisProposition48SingletonGaloisProof.lean`), with the target's rigidity
   and isobaric-invariance premises, makes `Π` stable under every `σ` in
   `Gal(D/Q.E)`. `conjugateSelfDualUnitaryCentralCharacter`
   (`HarrisConjugateSelfDualUnitaryCentralCharacterProof.lean`) gives `Π` a
   unitary central character. The rank satisfies `1 ≤ r`:
   `IsWeakAutomorphicInductionOf.rank_eq` gives `r + 1 = [R.E' : R.E]`, which is
   `[Q.E' : Q.E]` by step 1, and `Q.E' ≠ Q.E` because `Q.L`, the normal closure of
   `Q.E'/Q.E`, contains `D` of prime degree over `Q.E`.
4. **The child parameters.** `S` has unitary central character
   (`conjugateSelfDualUnitaryCentralCharacter`), and `R` is valid at the parity
   `[Q.E' : Q.E] - 1`. The child-parameter input, applied to its four premises
   (Euler constituent recovery being `cuspidalSpectralRigidityTC`'s third
   conjunct, or the target's rigidity premise), gives
   `R.HasInducedComplexPlaceParameters S.isoClass`. The second clause of
   `proposition48MackeyChildTransport` then gives, at every complex place `u` of
   `D`, a parameter `ds` of `Π` at `u` that is, up to order, the Langlands sum of
   the parameters of the Mackey character of `1` over the places of
   `Q.mackeyField D 1` above `u`.
5. **Every weak descent.** Let `c` be a weak descent of `Π` to `Q.E` and `S₀` a
   representative. `weakBaseChangeUnitaryCentralCharacter`
   (`HarrisWeakBaseChangeUnitaryCentralCharacterProof.lean`) gives `S₀` a unitary
   central character. `Q.E` is CM, hence totally complex.
   - *Supercuspidal at `Q.Ps.v`.* `splitPlaceNeConjPlace` distinguishes `Q.Ps.v`
     from its conjugate `Q.Ps.vᶜ`; `proposition48AuxiliaryStepPlaces` gives the
     unique places `w` and `wᶜ` of `D` above them, `wᶜ` the conjugate of `w`.
     `conjugateSelfDualSupercuspidalConjPlace` makes `Π` supercuspidal at `wᶜ`.
     Realize both witnesses on `Π` (`hasSupercuspidalComponent_iff`), take one
     presentation `P` of `Π` with irreducible local components
     (`cuspidalAllLocalIrreduciblePresentationExistence`) and move both
     supercuspidal components to `P`
     (`CuspidalSpectralPresentation.localComponent_isoClass_eq`,
     `LocalRealization.IsSupercuspidal.of_isoClass_eq`). B5r, applied with
     `(v, w)` first and `(vᶜ, wᶜ)` second, gives `c` a supercuspidal component at
     `Q.Ps.v`.
   - *Regular highest weight.* For a complex place `v` of `Q.E` choose a place
     `w` of `D` above it and `u = complexPlaceAbove v w`, with `ds` from step 4.
     The first clause of the complex-place compatibility input, applied to `S₀`
     and `Π` with the list `complexPlaceParameterTransport v w ds`, and
     `complexPlaceParameterTransport_involutive`, give `c` the parameter
     `complexPlaceParameterTransport v w ds` at `v`.
     `proposition48SingletonInducedParameter`
     (`HarrisProposition48SingletonInducedParameterProof.lean`) says that this list
     is the parameter at `v` of the representation induced from `Q.ξ`. So
     `Q.HasInducedComplexPlaceParameters c`. `Q.IsAuxiliaryValid` gives the
     parity algebraicity and conjugate inversion of `Q.ξ`, and `Q.IsSpaced` gives
     relative spacing; the regular-highest-weight input gives
     `c.HasRegularHighestWeight`.
6. **Selection.** The descent-selection input, applied with the target's Theorem
   1.2 with multiplicity, rigidity and cyclic stable descent premises to `Π`,
   gives a weak descent `c` of `Π` that is a weak automorphic induction of
   `Q.ξ`.
7. **The solution.** By step 5, `c` has regular highest weight, hence is regular
   algebraic (`IsoClass.HasRegularHighestWeight.isRegularAlgebraic`), and is
   supercuspidal at `Q.Ps.v`. `weakInductionConjugateInverseSelfDualTC`
   (`HarrisWeakInductionConjugateSelfDualTCProof.lean`), with the rigidity premise
   and the conjugate inversion of `Q.ξ`, makes `c` conjugate self-dual. So
   `Q.HasSolution`.

The regular highest weight of the descents is obtained from their complex-place
parameters, not from the child: a solution of the child is only regular
algebraic, which does not give regular highest weight. The parameters come from
the isobaric clauses of the complex-place compatibility through the child-parameter
input, because the child is a weak induction along a tower of base changes whose
intermediate stages need not be cuspidal.

## Route of the specialization to the unrestricted target

Given the premises of `Proposition48MultiplicitySingletonBranchStatement` (Theorem
1.2 with multiplicity, `CuspidalSpectralRigidityStatement`,
`Proposition48IsobaricInvarianceStatement` and `CyclicStableDescentStatement`),
apply the totally complex target with the same Theorem 1.2,
`cuspidalSpectralRigidityTC`
(`Langlands/Automorphic/Unramified/CuspidalSpectralRigidityTCProof.lean`),
`proposition48IsobaricInvarianceTC`
(`HarrisProposition48IsobaricInvarianceTCProof.lean`), and the totally complex
cyclic stable descent obtained from `CyclicStableDescentStatement` by forgetting
the totally complex instance of the base field. The remaining hypotheses and the
conclusion are identical.

## Sources

- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field,
  n < p*, Invent. Math. 134 (1998): Proposition 4.8 and its proof (printed
  pp. 201–203), for the singleton branch and the transport of the child; Lemma 1.6
  and its proof (printed pp. 188–189), for the descent and its local conditions.
- G. Henniart, *Sur la conjecture de Langlands locale pour GL_n*, J. Théor.
  Nombres Bordeaux 13 (2001), §§5.8–5.12 (printed pp. 180–182): the
  archimedean parameters of the descents and their use with Theorem 1.2 with
  multiplicity (§5.5).
- J. Arthur and L. Clozel, *Simple algebras, base change, and the advanced theory
  of the trace formula*, Ann. of Math. Stud. 120 (1989), III.5.1 and Lemma III.6.3,
  through the complex-place compatibility and cyclic stable descent statements.
