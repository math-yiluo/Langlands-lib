# Proof of the totally complex reduction of the restricted exact-stabilizer singleton branch

Module `Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerMultiplicitySingletonReductionTCProof`.

## Theorem

`proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchReductionTC :
Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchReductionTCStatement.{uF, uV}`,
in the namespace `Langlands.Global.Harris`, proves the statement of
`Langlands/Global/Arithmetic/HarrisProposition48ExactStabilizerMultiplicitySingletonReductionStatement.lean`:

```
Proposition48InducedParameterRegularHighestWeightStatement.{uF} →
Proposition48MultiplicitySingletonDescentSelectionTCStatement.{uF, uV} →
  Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchTCStatement.{uF, uV}
```

The universe levels `uF` (the local-field universe of `Proposition48Problem`) and `uV` (the
carrier universe) are independent. The first premise (interface 1) says that a cuspidal
class over `Q.E` with the complex-place parameters of the representation induced from a
spaced, algebraic, conjugate-inverse `Q.ξ` has regular highest weight; the second
(interface 2) is the descent step with Harris's Theorem 1.2 with multiplicity. The
conclusion, stated in `Langlands/Global/Arithmetic/HarrisProposition48MultiplicityStatement.lean`,
is the totally complex restricted exact-stabilizer singleton branch of the induction for
Harris (1998), Proposition 4.8: given Theorem 1.2 with multiplicity, the totally complex
spectral rigidity, the totally complex isobaric invariance, the totally complex cyclic
stable descent (B1 TC), the totally complex restricted supercuspidal descent (B5r TC), the
restricted complex-place compatibility (restricted B7) and the bridge premise, a problem `Q`
with `Q.IsAuxiliaryExactStabilizerValid` and `Q.IsSpaced`, a prime cyclic step `D` with one
Mackey double coset, and for every `a` a child `R` with an untwisted solution `S, T` and
`R.HasInducedComplexPlaceParameters S.isoClass`, `Q` has a solution with the induced
complex-place parameters (`Q.HasParameterSolution`).

The module also contains the private lemma `finrank_ne_one_of_prime_intermediateField`:
if `Q.L` is the normal closure of `Q.E'/Q.E` and some intermediate field of `Q.L/Q.E` has
prime degree over `Q.E`, then `[Q.E' : Q.E] ≠ 1`. If the degree were `1`, every
`Q.E`-embedding `φ` of `Q.E'` into `Q.L` would have image of degree `1`, hence
`φ.fieldRange = ⊥` (`IntermediateField.finrank_eq_one_iff`); the normal closure, which is
`⊤` (`Algebra.IsAlgebraic.isNormalClosure_iff`) and the supremum of these images
(`normalClosure_def`), would be `⊥`, so the intermediate field would be `⊥`, of degree `1`,
which is not prime.

## Proof

The proof follows the route of the statement's Markdown (steps 0–8 of the totally complex
form). Fix the two interfaces, the seven premises of the target and its data `Q`, `D`,
`hQes : Q.IsAuxiliaryExactStabilizerValid`, `Q.IsSpaced`, `Q.IsPrimeCyclicStep D`,
`Nat.card (Q.MackeyIndex D) = 1` and the children. Write `v₀ = Q.Ps.v`.

0. **Data.** `Proposition48Problem.IsAuxiliaryExactStabilizerValid.isAuxiliaryValid`
   (`HarrisProposition48ExactStabilizerData.lean`) gives `Q.IsAuxiliaryValid`. From it take
   the split imaginary quadratic field `Q.K₀`, the normal closure `Q.L` of `Q.E'/Q.E`, the
   prime `Q.p` in `v₀`, the parity algebraicity `IsAlgebraicAfterTwist ([Q.E' : Q.E] - 1) Q.ξ`
   and the conjugate inversion of `Q.ξ`; from `Q.IsPrimeCyclicStep D` take that `D/Q.E` is
   Galois, cyclic and of prime degree. `Q.L` is CM
   (`CMRealization.isCMField_of_normalClosure`) and Galois over `Q.E`, so `D` is CM
   (`CMRealization.isCMField_intermediateField`, both in
   `HarrisProposition48MackeyCMProof.lean`). The compactness of `AdeleQuotient D` is
   `compactSpace_adeleQuotient D`.
1. **The child of the trivial double coset.** Take the supplied child of `a = 1`: `R`,
   `ν`, `χs`, `r`, `S, T` over `R.E`, with `R.HasInducedComplexPlaceParameters S.isoClass`.
   `proposition48SingletonChildNormalization` (`HarrisProposition48SingletonChildProof.lean`)
   gives `[R.E' : R.E] = [Q.E' : Q.E]` and `R.IsSolution S.isoClass`: `S.isoClass` is a weak
   automorphic induction of `R.ξ`, conjugate self-dual and supercuspidal at `R.Ps.v`.
   The child's exact-stabilizer validity is not used.
2. **The constituent over `D`.** Unpacking `Q.IsAuxiliaryMackeyChild D 1 R` gives
   `e : R.E ≃+* D`, `e' : R.E' ≃+* Q.mackeyField D 1` compatible with the inclusions, `R.ξ`
   equal to the Mackey character of `1` transported along `e'`, and the lying-over clause
   for the place `finitePlaceEquiv e.symm R.Ps.v` of `D` over `v₀`. Put
   `T₀ = S.arithmeticComap e.symm`. `proposition48MackeyChildTransport`
   (`HarrisProposition48MackeyChildTransportProof.lean`) makes `T₀.isoClass` a Mackey
   constituent of `1` (first clause) and, from the child's parameters, gives `T₀.isoClass`
   at every complex place `u` of `D` a parameter that is, up to order, the Langlands sum
   over the places of `Q.mackeyField D 1` above `u` of parameters of the Mackey character
   (second clause). `arithmeticComapConjugateSelfDual`
   (`Langlands/Automorphic/ArithmeticComapConjugateSelfDualProof.lean`) makes `T₀`
   conjugate self-dual, and `conjugateSelfDualUnitaryCentralCharacter`
   (`HarrisConjugateSelfDualUnitaryCentralCharacterProof.lean`) gives it a unitary central
   character.
3. **The auxiliary places of `D`.** Let `w₀` be the place `finitePlaceEquiv e.symm R.Ps.v`
   of `D` above `v₀` (step 2). `proposition48AuxiliaryStepPlaces`
   (`HarrisProposition48AuxiliaryStepPlacesProof.lean`), applied to `Q`, `D` (CM),
   `Q.IsAuxiliaryValid` and `w₀`, gives a place `wc` of `D` above `conjPlace Q.E v₀` with
   `wc = conjPlace D w₀`, and says that `w₀` and `wc` are the only places of `D` above `v₀`
   and above `conjPlace Q.E v₀`. `arithmeticComapSupercuspidalComponent`
   (`Langlands/Automorphic/ArithmeticComapSupercuspidalComponentProof.lean`) makes
   `T₀.isoClass` supercuspidal at `w₀`, and `conjugateSelfDualSupercuspidalConjPlace`
   (`HarrisConjugateSelfDualSupercuspidalConjPlaceProof.lean`) makes it supercuspidal at
   `conjPlace D w₀ = wc`. `splitPlaceNeConjPlace` (`HarrisSplitPlaceNeConjPlaceProof.lean`)
   gives `v₀ ≠ conjPlace Q.E v₀`.
4. **One presentation.** `IsoClass.hasSupercuspidalComponent_iff`
   (`Langlands/Automorphic/SupercuspidalComponent.lean`) turns the two class-level facts of
   step 3 into presentations `P₁` and `P₂` of `T₀`, with local factors in `uV`,
   supercuspidal at `w₀` and at `wc` respectively.
   `cuspidalAllLocalIrreduciblePresentationExistence`
   (`Langlands/Automorphic/CuspidalAllLocalIrreduciblePresentationProof.lean`), applied to
   `P₁`, gives a presentation `P₀` of `T₀` whose local components are irreducible and
   admissible at every finite place, and `CuspidalSpectralPresentation.exists_small`
   (`Langlands/Automorphic/CuspidalPresentationUniverse.lean`) gives a presentation `P` of
   `T₀` with local factors in `uV` with the same property. (This replaces the
   `universeLift` step of the statement's route by an existence statement with the same
   effect.) A supercuspidal local realization is irreducible, so
   `CuspidalSpectralPresentation.localComponent_isoClass_eq`
   (`Langlands/Automorphic/AssociatedPresentationComparison.lean`) makes the components of
   `P₁` and `P` at `w₀`, and those of `P₂` and `P` at `wc`, isomorphic;
   `LocalRealization.IsSupercuspidal.of_isoClass_eq` makes `P` supercuspidal at `w₀` and
   at `wc`.
5. **Galois stability.** `proposition48SingletonMackeyGaloisStableTC`
   (`HarrisProposition48SingletonGaloisProof.lean`), applied to the target's totally
   complex rigidity and isobaric-invariance premises, `Q.L` the normal closure and the
   single double coset, makes `T₀.isoClass` stable under every element of `Gal(D/Q.E)`.
6. **The descents.** Let `c` be a class over `Q.E` of which `T₀.isoClass` is a weak base
   change, and `S₀` a representative. `weakBaseChangeUnitaryCentralCharacter`
   (`HarrisWeakBaseChangeUnitaryCentralCharacterProof.lean`) gives `S₀` a unitary central
   character.
   - *Supercuspidality.* B5r TC over the totally complex (CM) field `Q.E`, with the
     places `(v, w) = (v₀, w₀)` and `(v', w') = (conjPlace Q.E v₀, wc)`, the presentation
     `P` of step 4, the uniqueness of `w₀` and `wc`, `conjPlace Q.E v₀ ≠ v₀`, the primality
     of `[D : Q.E]`, the unitarity of `S₀` and the weak base change, makes `c`
     supercuspidal at `v₀`. With the two pairs exchanged it makes `c` supercuspidal at
     `conjPlace Q.E v₀`.
   - *Parameters.* For a complex place `v` of `Q.E` choose a place `w` of `D` above it
     (`nonempty_infinitePlacesAbove`,
     `Langlands/Automorphic/Unramified/CyclicWeakBaseChangeComplexPlaceComparisons.lean`)
     and take the parameter `ds` of `T₀.isoClass` at `complexPlaceAbove v w` from step 2.
     The first clause of restricted B7, applied with `v₀`, `w₀`, `wc`, the uniqueness of
     `w₀`, `wc` and `v₀ ≠ conjPlace Q.E v₀` (step 3), the unitarity of `S₀` and `T₀`, the
     supercuspidality of `c` at `v₀` and `conjPlace Q.E v₀` (item above) and of `T₀` at
     `w₀` and `wc` (step 3), and the weak base change, together with
     `complexPlaceParameterTransport_involutive`
     (`Langlands/Automorphic/Unramified/ComplexPlaceParameterTransportInvolution.lean`),
     gives `c` the parameter `complexPlaceParameterTransport v w ds` at `v`.
     `proposition48SingletonInducedParameter`
     (`HarrisProposition48SingletonInducedParameterProof.lean`), with the normal closure
     and the single double coset, says that this list is the parameter at `v` of the
     representation induced from `Q.ξ`. Hence `Q.HasInducedComplexPlaceParameters c`.
   - *Regular highest weight.* Interface 1, with the parity algebraicity and conjugate
     inversion of `Q.ξ` (step 0) and its relative spacing (the second clause of
     `Q.IsSpaced`), gives `c.HasRegularHighestWeight`.
7. **Selection.** For `1 ≤ r`: `IsWeakAutomorphicInductionOf.rank_eq` gives
   `r + 1 = [R.E' : R.E]`, which is `[Q.E' : Q.E]` by step 1; this degree is positive and,
   by `finrank_ne_one_of_prime_intermediateField` applied to `D`, not `1`. Interface 2,
   applied to the target's Theorem 1.2 with multiplicity, totally complex rigidity and
   B1 TC premises, to `Q`, `D`, `Q.IsAuxiliaryValid`, `Q.IsSpaced`, the step, the single
   double coset, `T₀` and steps 2, 5 and 6 (regular highest weight and supercuspidality at
   `v₀` of every descent), gives a class `c : IsoClass Q.E r` with `T₀.isoClass` a weak base
   change of `c` and `c` a weak automorphic induction of `Q.ξ`.
8. **The solution.** By step 6, `c` has regular highest weight, hence is regular
   algebraic (`IsoClass.HasRegularHighestWeight.isRegularAlgebraic`,
   `Langlands/Automorphic/RegularHighestWeight.lean`), is supercuspidal at `v₀` and has the
   induced complex-place parameters. `weakInductionConjugateInverseSelfDualTC`
   (`HarrisWeakInductionConjugateSelfDualTCProof.lean`), with the rigidity premise and the
   conjugate inversion of `Q.ξ`, makes `c` conjugate self-dual. So `Q.IsSolution c` and
   `Q.HasInducedComplexPlaceParameters c`: `Q.HasParameterSolution` holds with the
   witnesses `r` and `c`, where `c : IsoClass Q.E r` is a class of representations of
   `GL_(r+1)`, so `c` has rank `r + 1 = [Q.E' : Q.E]`.

The bridge premise `CuspidalComplexParameterBridgeTCStatement` of the target is not used:
interface 1 reads regular highest weight off the parameters. Neither are the children of
the double cosets `a ≠ 1`, nor the parts of the child of `1` other than those named above.
Modules named without a directory are in `Langlands/Global/Arithmetic/`.

## Sources

- M. Harris, *The local Langlands conjecture for `GL(n)` over a `p`-adic field, `n < p`*,
  Invent. Math. 134 (1998), 177–210 (registered `harris-1998-local-langlands`):
  Proposition 4.8 and its proof (printed pp.201–203), for the Galois stability of the
  constituent and the singleton case; the proof of Lemma 1.6 (printed pp.188–189), for the
  descent and the infinity type of a descent; condition (4.12), in the proof of Lemma 4.7
  (printed p.204).
- G. Henniart, *Sur la conjecture de Langlands locale pour `GL_n`*, J. Théor. Nombres
  Bordeaux 13 (2001), 167–187 (registered `henniart-2001-langlands-locale-gln-jtnb`): §5.5
  (Theorem 1.2 with multiplicity) and §§5.9–5.12 (printed pp.180–182), for the descent
  step.
- Plan note, registered `operator-external-inputs-plan-2026-11-16`,
  `external-inputs-plan.tex`: Remark 4.2 (lines 859–894), claim (3) for a fibre with one
  element, used for the supercuspidality of the descents through B5r; the infinity type of
  a descent through the archimedean compatibility of base change (lines 910–912), used
  through restricted B7.
