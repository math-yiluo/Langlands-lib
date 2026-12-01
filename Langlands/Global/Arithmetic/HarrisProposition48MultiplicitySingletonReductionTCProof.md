# Named-input reduction of the totally complex singleton branch with multiplicity

Module `Langlands.Global.Arithmetic.HarrisProposition48MultiplicitySingletonReductionTCProof`.

## Theorem

`proposition48MultiplicitySingletonBranchTCReduction :
Proposition48MultiplicitySingletonBranchTCReductionStatement.{uF, uV}` proves the
statement of
`Langlands/Global/Arithmetic/HarrisProposition48MultiplicitySingletonReductionStatement.lean`:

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

The conclusion is the totally complex singleton branch of the induction for Harris
(1998), Proposition 4.8, with Harris's Theorem 1.2 with multiplicity
(`Harris1998Theorem12CuspidalMultiplicityStatement`, after Henniart 2001, §5.5), stated
in `Langlands/Global/Arithmetic/HarrisProposition48MultiplicityStatement.lean`: given
Theorem 1.2 with multiplicity, the totally complex spectral rigidity, the totally
complex isobaric invariance and the totally complex cyclic stable descent, a problem `Q`
with `Q.IsAuxiliaryValid` and `Q.IsSpaced`, a prime cyclic step `D` with one Mackey
double coset, and for every `a` a child `R` at the parent parity with an untwisted
solution, `Q` has a solution (`Q.HasSolution`).

The module also contains the private lemma `finrank_ne_one_of_prime_intermediateField`:
if `Q.L` is the normal closure of `Q.E'/Q.E` and some intermediate field of `Q.L/Q.E`
has prime degree over `Q.E`, then `[Q.E' : Q.E] ≠ 1`. If the degree were `1`, every
`Q.E`-embedding `φ` of `Q.E'` into `Q.L` would have image of degree `1`, hence
`φ.fieldRange = ⊥` (`IntermediateField.finrank_eq_one_iff`); the normal closure, which
is `⊤` (`Algebra.IsAlgebraic.isNormalClosure_iff`) and the supremum of these images
(`normalClosure_def`), would be `⊥`, so the intermediate field would be `⊥`, of degree
`1`, which is not prime.

## Proof

The proof follows the route recorded in the Markdown of the statement module. Fix the
seven inputs, the four premises of the target and its data `Q`, `D`. From
`Q.IsAuxiliaryValid` take the split imaginary quadratic field, the normal closure
`Q.L` of `Q.E'/Q.E`, the auxiliary prime in `Q.Ps.v`, the parity algebraicity and the
conjugate inversion of `Q.ξ`; from `Q.IsPrimeCyclicStep D` take that `D/Q.E` is Galois,
cyclic and of prime degree. `Q.L` is CM (`CMRealization.isCMField_of_normalClosure`)
and Galois over `Q.E`, so `D` is CM (`CMRealization.isCMField_intermediateField`,
`Langlands/Global/Arithmetic/HarrisProposition48MackeyCMProof.lean`).

1. **The child of the identity coset.** Take the supplied child of `a = 1`: `R`, `ν`,
   `χs`, `r` and `S, T` over `R.E`. `proposition48SingletonChildNormalization`
   (`HarrisProposition48SingletonChildProof.lean`) gives
   `[R.E' : R.E] = [Q.E' : Q.E]` and `R.IsSolution S.isoClass`: `S.isoClass` is a weak
   automorphic induction of `R.ξ`, regular algebraic, conjugate self-dual and
   supercuspidal at `R.Ps.v`. Regular algebraicity is not used below.
2. **Transport to `D`.** Unpacking `Q.IsAuxiliaryMackeyChild D 1 R` gives
   `e : R.E ≃+* D`, `e' : R.E' ≃+* Q.mackeyField D 1` compatible with the inclusions,
   `R.ξ` equal to the Mackey character of `1` transported along `e'`, and that the
   place `finitePlaceEquiv e.symm R.Ps.v` of `D` lies over `Q.Ps.v`; call it `w₀`. Put
   `T₀ = S.arithmeticComap e.symm`. The first clause of
   `proposition48MackeyChildTransport`
   (`HarrisProposition48MackeyChildTransportProof.lean`) makes `T₀.isoClass` a Mackey
   constituent of `1`; `arithmeticComapConjugateSelfDual` and
   `arithmeticComapSupercuspidalComponent`
   (`Langlands/Automorphic/ArithmeticComapConjugateSelfDualProof.lean`,
   `Langlands/Automorphic/ArithmeticComapSupercuspidalComponentProof.lean`) make it
   conjugate self-dual and supercuspidal at `w₀`.
3. **Hypotheses of the descent step.** `proposition48SingletonMackeyGaloisStableTC`
   (`HarrisProposition48SingletonGaloisProof.lean`), applied to the target's rigidity
   and isobaric-invariance premises, `Q.L` the normal closure and the single double
   coset, makes `T₀.isoClass` stable under every element of `Gal(D/Q.E)`.
   `conjugateSelfDualUnitaryCentralCharacter`
   (`HarrisConjugateSelfDualUnitaryCentralCharacterProof.lean`) gives `T₀` a unitary
   central character. For `1 ≤ r`: `IsWeakAutomorphicInductionOf.rank_eq` gives
   `r + 1 = [R.E' : R.E]`, which is `[Q.E' : Q.E]` by step 1; this degree is positive
   and, by `finrank_ne_one_of_prime_intermediateField` applied to `D`, not `1`.
4. **The child parameters.** `S` has unitary central character
   (`conjugateSelfDualUnitaryCentralCharacter` over `R.E`). The child-parameter input,
   applied to the totally complex isobaric base change, the complex-place
   compatibility, the Hecke-family comparison and Euler constituent recovery (the third
   conjunct of the target's rigidity premise), to `R` valid at the parity
   `[Q.E' : Q.E] - 1` and to `S`, gives `R.HasInducedComplexPlaceParameters S.isoClass`.
   The second clause of `proposition48MackeyChildTransport` then gives, at every
   complex place `u` of `D`, a parameter `ds` of `T₀.isoClass` at `u` that is, up to
   order, the Langlands sum over the places of `Q.mackeyField D 1` above `u` of
   parameters of the Mackey character of `1`.
5. **The auxiliary places.** `splitPlaceNeConjPlace`
   (`HarrisSplitPlaceNeConjPlaceProof.lean`) gives `Q.Ps.v ≠ conjPlace Q.E Q.Ps.v`.
   `proposition48AuxiliaryStepPlaces` (`HarrisProposition48AuxiliaryStepPlacesProof.lean`)
   gives a place `wc` of `D` over `conjPlace Q.E Q.Ps.v` equal to `conjPlace D w₀`, and
   that `w₀` and `wc` are the only places of `D` over `Q.Ps.v` and its conjugate.
   `conjugateSelfDualSupercuspidalConjPlace`
   (`HarrisConjugateSelfDualSupercuspidalConjPlaceProof.lean`) makes `T₀.isoClass`
   supercuspidal at `wc`. Both supercuspidal components are realized by presentations
   `P₁`, `P₂` of `T₀` (`IsoClass.hasSupercuspidalComponent_iff`).
   `cuspidalAllLocalIrreduciblePresentationExistence`
   (`Langlands/Automorphic/CuspidalAllLocalIrreduciblePresentationProof.lean`) gives a
   presentation of `T₀` whose local components are all irreducible and admissible, and
   `CuspidalSpectralPresentation.exists_small`
   (`Langlands/Automorphic/CuspidalPresentationUniverse.lean`) moves it to the carrier
   universe `uV`; call it `P`. At `w₀` and at `wc` the irreducible components of `P₁`,
   `P₂` and `P` have the same class
   (`CuspidalSpectralPresentation.localComponent_isoClass_eq`,
   `Langlands/Automorphic/AssociatedPresentationComparison.lean`), so the local
   components of `P` at `w₀` and at `wc` are supercuspidal
   (`LocalRealization.IsSupercuspidal.of_isoClass_eq`,
   `Langlands/Automorphic/SupercuspidalComponent.lean`).
6. **Every weak descent.** Let `c` be a class over `Q.E` with `T₀.isoClass` a weak base
   change of `c`, and `S₀` a representative. `weakBaseChangeUnitaryCentralCharacter`
   (`HarrisWeakBaseChangeUnitaryCentralCharacterProof.lean`) gives `S₀` a unitary
   central character.
   - *Regular highest weight.* For a complex place `v` of `Q.E` choose a place `w` of
     `D` above it (`nonempty_infinitePlacesAbove`,
     `Langlands/Automorphic/Unramified/CyclicWeakBaseChangeComplexPlaceComparisons.lean`)
     and take `ds` of step 4 at `complexPlaceAbove v w`. The first clause of the
     complex-place compatibility input, applied to `S₀` and `T₀` with the list
     `complexPlaceParameterTransport v w ds`, together with
     `complexPlaceParameterTransport_involutive`
     (`Langlands/Automorphic/Unramified/ComplexPlaceParameterTransportInvolution.lean`),
     gives `c` the parameter `complexPlaceParameterTransport v w ds` at `v`.
     `proposition48SingletonInducedParameter`
     (`HarrisProposition48SingletonInducedParameterProof.lean`) says that this list is
     the parameter at `v` of the representation induced from `Q.ξ`. Hence
     `Q.HasInducedComplexPlaceParameters c`, and the regular-highest-weight input,
     with the parity algebraicity and conjugate inversion of `Q.ξ` and its relative
     spacing (the second clause of `Q.IsSpaced`), gives `c.HasRegularHighestWeight`.
   - *Supercuspidal at `Q.Ps.v`.* B5r, applied over the totally complex field `Q.E`
     with the places `(Q.Ps.v, w₀)` and `(conjPlace Q.E Q.Ps.v, wc)`, the presentation
     `P` of `T₀`, the unitary central character of `S₀` and the weak base change, gives
     `c.HasSupercuspidalComponent Q.Ps.v`.
7. **Selection.** The descent-selection input, applied to the target's Theorem 1.2
   with multiplicity, rigidity and cyclic stable descent premises, to `Q`, `D` and to
   `T₀` with steps 2, 3 and 6, gives a class `c` over `Q.E` with `T₀.isoClass` a weak
   base change of `c` and `c` a weak automorphic induction of `Q.ξ`.
8. **The solution.** By step 6, `c` has regular highest weight, hence is regular
   algebraic (`IsoClass.HasRegularHighestWeight.isRegularAlgebraic`,
   `Langlands/Automorphic/RegularHighestWeight.lean`), and is supercuspidal at
   `Q.Ps.v`. `weakInductionConjugateInverseSelfDualTC`
   (`HarrisWeakInductionConjugateSelfDualTCProof.lean`), with the rigidity premise and
   the conjugate inversion of `Q.ξ`, makes `c` conjugate self-dual. So `Q.HasSolution`
   holds with rank `r` and the class `c`.

The children of the double cosets `a ≠ 1` and the parts of the child of `1` other
than those used above are not used.

## Sources

- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field, n < p*,
  Invent. Math. 134 (1998): Proposition 4.8 and its proof (printed pp. 201–203), for
  the singleton branch and the transport of the child; Lemma 1.6 and its proof
  (printed pp. 188–189), for the descent and its local conditions.
- G. Henniart, *Sur la conjecture de Langlands locale pour GL_n*, J. Théor. Nombres
  Bordeaux 13 (2001), §5.5 (Theorem 1.2 with multiplicity) and §§5.8–5.12 (printed
  pp. 180–182), for the archimedean parameters of the descents.
