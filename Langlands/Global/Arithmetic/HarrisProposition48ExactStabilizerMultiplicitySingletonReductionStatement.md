# Reduction of the restricted exact-stabilizer singleton branch with multiplicity

Module `Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerMultiplicitySingletonReductionStatement`.
Statements only (Prop-valued definitions); nothing is proved here.

## Statements

Both definitions are in the namespace `Langlands.Global.Harris`, with the universe
parameters `uF uV`.

```lean
def Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchReductionTCStatement :
    Prop :=
  Proposition48InducedParameterRegularHighestWeightStatement.{uF} →
  Proposition48MultiplicitySingletonDescentSelectionTCStatement.{uF, uV} →
    Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchTCStatement.{uF, uV}

def Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchReductionStatement :
    Prop :=
  Proposition48InducedParameterRegularHighestWeightStatement.{uF} →
  Proposition48MultiplicitySingletonDescentSelectionTCStatement.{uF, uV} →
    Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchStatement.{uF, uV}
```

- `Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchReductionTCStatement.{uF, uV}`:
  the two interfaces below imply
  `Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchTCStatement.{uF, uV}`.
- `Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchReductionStatement.{uF, uV}`:
  the same two interfaces imply
  `Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchStatement.{uF, uV}`.

Both targets are in module `HarrisProposition48MultiplicityStatement`, unchanged. They are
the singleton branch of the induction for Harris (1998), Proposition 4.8, under
condition (4.12), with Harris's Theorem 1.2 with multiplicity
(`Harris1998Theorem12CuspidalMultiplicityStatement`) and the restricted supercuspidal
descent B5r (`RestrictedCyclicWeakBaseChangeSupercuspidalStatement`, or its TC form) among
their premises. The premises of the targets stay premises of the targets: the reductions
add the two interfaces in front.

| # | Interface | Module |
|---|---|---|
| 1 | `Proposition48InducedParameterRegularHighestWeightStatement.{uF}` | `HarrisProposition48RegularHighestWeightStatement` |
| 2 | `Proposition48MultiplicitySingletonDescentSelectionTCStatement.{uF, uV}` | `HarrisProposition48MultiplicityStatement` |

Interface 1: over a problem `Q` with `IsAlgebraicAfterTwist ([E' : E] - 1) Q.ξ`,
`IsRelativelySpaced Q.E Q.ξ` and `IsConjugateInverse Q.ξ`, a cuspidal class over `Q.E` that
has the complex-place parameters of the representation induced from `Q.ξ`
(`Q.HasInducedComplexPlaceParameters c`) has regular highest weight
(`c.HasRegularHighestWeight`). Interface 2 is the descent step: among the cyclic descents to
`Q.E` of a Galois-stable Mackey constituent over the step field `D`, one weakly induces
`Q.ξ`. Interface 2 is stated only in a totally complex form: its premises are the TC forms
of rigidity and of B1, and it assumes `[IsCMField D]`. Both reductions use it, since `Q.E` is
a CM field and so is every step field `D`. This module proves neither interface. The
Library module `HarrisProposition48DescentMultiplicityReduction` derives interface 2 from
five named inputs after Henniart (2001), §§5.10–5.12
(`proposition48DescentMultiplicityReduction`).

Universes: `uF` is the local-field universe of `Proposition48Problem` and `uV` the carrier
universe. The number fields of the problems are in `Type`, so the general statements used on
the route below are used at field universe `0`.

## Proof route (not formalized here)

The route follows Harris's singleton case (Proposition 4.8, proof, printed pp.202–203):
the constituent of the trivial double coset over `D` is Galois stable, it is the base change
of `[D : E]` cuspidal classes over `E`, and one of them weakly induces `ξ` (proof of Lemma
1.6, in the form with multiplicity of Henniart 2001, §§5.9–5.12). The supercuspidality of
the descents at the auxiliary place is the plan note's claim (3) of Remark 4.2 for a fibre
with one element, which the note calls B5; the targets have it in the restricted two-place
form B5r. Their archimedean parameters come from restricted B7. Apart from the two
interfaces and the premises of the targets, every statement used below is proved in the
Library; the table at the end lists the proving declarations and their modules.

Fix `Q`, `D` with `Q.IsAuxiliaryExactStabilizerValid`, `Q.IsSpaced`,
`Q.IsPrimeCyclicStep D`, `Nat.card (Q.MackeyIndex D) = 1`, and the children's
solutions. Write `n = [Q.E' : Q.E]` and `v₀ = Q.Ps.v`.

### The totally complex form

0. **Data.** `Proposition48Problem.IsAuxiliaryExactStabilizerValid.isAuxiliaryValid` gives
   `Q.IsAuxiliaryValid`, which is the validity that interface 2 and the singleton
   statements below require. Validity supplies `IsNormalClosure Q.E Q.E' Q.L`, the split
   prime `p` of the imaginary quadratic field `K₀` with `(p : 𝓞 Q.E) ∈ v₀.asIdeal`,
   `HasUniquePlaceAbove Q.L v₀` and `HasUniquePlaceAbove Q.L (conjPlace Q.E v₀)`,
   `IsAlgebraicAfterTwist (n - 1) Q.ξ` and `IsConjugateInverse Q.ξ`; `Q.IsSpaced` supplies
   `IsRelativelySpaced Q.E Q.ξ`. `Q.IsPrimeCyclicStep D` supplies `IsGalois Q.E D`,
   `IsCyclic (D ≃ₐ[Q.E] D)` and the primality of `[D : Q.E]`. `Q.L` is a CM field, being
   the normal closure of the CM extension `Q.E'/Q.E`
   (`Langlands.Global.CMRealization.isCMField_of_normalClosure`), so `D` is a CM field
   (`Langlands.Global.CMRealization.isCMField_intermediateField`). The compactness
   instance on `AdeleQuotient D` is `Langlands.Global.compactSpace_adeleQuotient D`.
1. **The child of the trivial double coset.** The hypothesis at `a = 1` gives `R`, `ν`,
   `χs`, `r`, `S`, `T` with `Q.IsAuxiliaryMackeyChild D 1 R` and
   `R.IsUntwistedSolution ν S T`, and `R.HasInducedComplexPlaceParameters S.isoClass`.
   `Proposition48SingletonChildNormalizationStatement` gives `[R.E' : R.E] = n`, `ν = 1`,
   `S.isoClass = T.isoClass` and `R.IsSolution S.isoClass`: `S` weakly induces `R.ξ`, is
   regular algebraic, conjugate self-dual and supercuspidal at `R.Ps.v`.
2. **The constituent over `D`.** The child supplies `e : R.E ≃+* D` and
   `e' : R.E' ≃+* Q.mackeyField D 1` with the compatibilities of
   `Proposition48MackeyChildTransportStatement`. Put `T₀ := S.arithmeticComap e.symm`,
   a cuspidal realization over `D` of the rank `r + 1` of `S`. The transport statement makes
   `T₀.isoClass` a Mackey constituent of `1`, and gives `T₀` at every complex place `u` of
   `D` a parameter that is, up to order, the Langlands sum of the parameters of the Mackey
   character at the places of `Q.mackeyField D 1` above `u`.
   `ArithmeticComapConjugateSelfDualStatement` makes `T₀` conjugate self-dual, and
   `ConjugateSelfDualUnitaryCentralCharacterStatement` over `D` gives it a unitary central
   character (`HasUnitaryCentralCharacter`).
3. **The auxiliary places of `D`.** The child relation `Q.IsAuxiliaryMackeyChild D 1 R` is
   `IsMackeyChild` for the paddings `Q.auxiliaryPadding` and `R.auxiliaryPadding`, which
   take the auxiliary place `Ps` as their place `P`; with the `e` of step 2 it contains the
   lying-over clause `(finitePlaceEquiv e.symm R.Ps.v).asIdeal.LiesOver v₀.asIdeal`. So
   `w₀ := ⟨finitePlaceEquiv e.symm R.Ps.v, _⟩` is a place of `D` above `v₀`
   (`FinitePlacesAbove D v₀`). `Proposition48AuxiliaryStepPlacesStatement`, applied to `Q`,
   `D` (CM by step 0), `Q.IsAuxiliaryValid` and this `w₀`, says that `w₀` is the only place
   of `D` above `v₀`, and gives a place `wc` of `D` above `conjPlace Q.E v₀`, the only one,
   with `wc = conjPlace D w₀`. `ArithmeticComapSupercuspidalComponentStatement`, applied to
   `e.symm` and to the supercuspidal component of `S.isoClass` at `R.Ps.v` (step 1), gives
   the class of `T₀` a supercuspidal component at `finitePlaceEquiv e.symm R.Ps.v`, the
   underlying place of `w₀`. `ConjugateSelfDualSupercuspidalConjPlaceStatement` over `D`,
   with step 2, gives it a supercuspidal component at `conjPlace D w₀`, the underlying place
   of `wc`. `SplitPlaceNeConjPlaceStatement` gives `v₀ ≠ conjPlace Q.E v₀`.
4. **One presentation.** B5r TC asks for a single presentation of the base change, with
   local factors in the carrier universe `uV`, whose components at `w₀` and at `wc` are both
   supercuspidal. The two facts of step 3 are class-level: `HasSupercuspidalComponent`
   quantifies over a representative of the class and a presentation of it, so their two
   witnesses may live on different realizations. The following declarations, all in
   `Langlands.Automorphic`, give one presentation of `T₀` itself.
   - `CuspidalOperatorRealization.IsoClass.hasSupercuspidalComponent_iff`, applied to `T₀`,
     turns each of the two facts into a presentation of `T₀`: a presentation `P₁` (local
     factors in `uV`) whose component at `w₀` is supercuspidal, and a presentation `P₂`
     whose component at `wc` is supercuspidal.
   - `cuspidalAllLocalIrreduciblePresentationExistence`, applied to `T₀` and `P₁`, gives a
     presentation `P₀` of `T₀` (local factors in the field universe) whose local components
     are irreducible and admissible at every finite place.
   - A supercuspidal local realization is irreducible (`LocalRealization.IsSupercuspidal`).
     So `CuspidalSpectralPresentation.localComponent_isoClass_eq`, applied to the
     presentations `P₀` and `P₁` of `T₀` at `w₀`, and to `P₀` and `P₂` at `wc`, makes the
     components of `P₀` at these places isomorphic to the supercuspidal components of `P₁`
     and `P₂`. By `LocalRealization.IsSupercuspidal.of_isoClass_eq`, `P₀` is supercuspidal
     at `w₀` and at `wc`.
   - `CuspidalSpectralPresentation.universeLift` moves `P₀` to local factors in `uV`, and
     keeps its local components up to isomorphism
     (`CuspidalSpectralPresentation.universeLift_localComponent_isoClass`). By
     `LocalRealization.IsSupercuspidal.of_isoClass_eq` again, the lifted presentation `P` of
     `T₀` is supercuspidal at `w₀` and at `wc`.
5. **Galois stability.** `Proposition48SingletonMackeyGaloisStableTCStatement`, applied to
   the premises `CuspidalSpectralRigidityTCStatement` and
   `Proposition48IsobaricInvarianceTCStatement` of the target, makes `T₀.isoClass` stable
   under every element of `Gal(D/Q.E)`.
6. **The descents.** Let `c` be a cuspidal class over `Q.E` of which `T₀.isoClass` is a weak
   base change, and `S_c` a realization of `c`.
   - `WeakBaseChangeUnitaryCentralCharacterStatement` gives `S_c` a unitary central
     character.
   - B5r TC (premise of the target), with `F = Q.E`, `E = D`, `v = v₀`, `w = w₀`,
     `v' = conjPlace Q.E v₀`, `w' = wc`, `S = S_c`, `T = T₀` and the presentation `P` of
     step 4, makes `c` supercuspidal at `v₀`; its other hypotheses are the uniqueness of
     `w₀` and `wc` and `v₀ ≠ conjPlace Q.E v₀` (step 3), the primality of `[D : Q.E]`
     (step 0) and the unitarity of `S_c` (item above). With the roles of the two places
     exchanged, it makes `c` supercuspidal at `conjPlace Q.E v₀`. `Q.E` is totally complex,
     being CM.
   - Restricted B7, part (1) (premise of the target), applies to `S_c` and `T₀`: `Q.E` is
     CM, `D/Q.E` is cyclic of prime degree, and steps 2, 3 and the two items above give its
     hypotheses at `v₀`, `w₀` and `wc`. For a complex place `v` of `Q.E` and a place `w` of
     `D` above it, it says that `c` has the parameter `ds` at `v` if and only if `T₀` has the
     parameter `complexPlaceParameterTransport v w ds` at `complexPlaceAbove v w`.
   - Take for `ds` the transport along `w` of the parameter of `T₀` at
     `complexPlaceAbove v w` from step 2. By `complexPlaceParameterTransport_involutive`,
     restricted B7(1) makes `ds` a parameter of `c` at `v`, and
     `Proposition48SingletonInducedParameterStatement` (with `IsNormalClosure` and the
     single Mackey class) says that `ds` is the parameter at `v` of the representation
     induced from `Q.ξ`. So `Q.HasInducedComplexPlaceParameters c`.
   - Interface 1, with the facts of step 0, gives `c.HasRegularHighestWeight`.
7. **Selection.** `n ≥ 2`, since `D ⊆ Q.L` has prime degree over `Q.E` and `Q.L` is the
   normal closure of `Q.E'/Q.E`. `S` weakly induces `R.ξ`, so
   `CuspidalOperatorRealization.IsoClass.IsWeakAutomorphicInductionOf.rank_eq` and step 1
   give `r + 1 = n`, hence `1 ≤ r`.
   Interface 2, applied to the premises Theorem 1.2 with multiplicity,
   `CuspidalSpectralRigidityTCStatement` and `CyclicStableDescentTCStatement` of the target,
   to `Q`, `D`, `T₀` and steps 0–6, gives a cyclic descent `c` of `T₀.isoClass` that weakly
   induces `Q.ξ`.
8. **The solution.** `c` weakly induces `Q.ξ`. It is regular algebraic
   (`CuspidalOperatorRealization.IsoClass.HasRegularHighestWeight.isRegularAlgebraic`, from
   step 6). It is conjugate self-dual by
   `WeakInductionConjugateInverseSelfDualTCStatement` with the rigidity premise, since
   `Q.ξ` is conjugate inverse. It is supercuspidal at `v₀` and has the induced complex-place
   parameters (step 6). So `Q.IsSolution c` and `Q.HasInducedComplexPlaceParameters c`,
   which is `Q.HasParameterSolution`.

The premise `CuspidalComplexParameterBridgeTCStatement` of the target is not used on this
route: interface 1 reads regular highest weight off the parameters directly.

### The general form

The general target has the unrestricted premises in place of the TC ones. The route reduces
it to the totally complex form:

- B1 (`CyclicStableDescentStatement`) gives B1 TC (`CyclicStableDescentTCStatement`) by
  forgetting the instance `[NumberField.IsTotallyComplex F]`: the two bodies are otherwise
  the same.
- B5r (`RestrictedCyclicWeakBaseChangeSupercuspidalStatement`) gives B5r TC
  (`RestrictedCyclicWeakBaseChangeSupercuspidalTCStatement`): over a totally complex `F`,
  every infinite place of `E` lies over a complex place of `F`, so it is unramified (Mathlib
  `NumberField.InfinitePlace.isUnramified_iff`), which supplies the instance
  `[IsUnramifiedAtInfinitePlaces F E]` that B5r assumes and B5r TC does not.
- `CuspidalSpectralRigidityTCStatement` and `Proposition48IsobaricInvarianceTCStatement` are
  proved in the Library (`Langlands.Automorphic.Unramified.cuspidalSpectralRigidityTC`,
  `proposition48IsobaricInvarianceTC`); the unrestricted rigidity and invariance premises of
  the general target are then not used.

The other premises (Theorem 1.2 with multiplicity, restricted B7, the bridge) and the body are
the same in both forms.

### Relation to the targets with B5

The targets with B5 in place of B5r,
`Proposition48ExactStabilizerMultiplicitySingletonBranchStatement` and its TC form
`Proposition48ExactStabilizerMultiplicitySingletonBranchTCStatement` (module
`HarrisProposition48MultiplicityStatement`), differ from the restricted targets only in their
fifth premise: B5 (`CyclicWeakBaseChangeSupercuspidalStatement`, resp. its TC form) in place
of B5r (resp. B5r TC). B5 implies B5r by forgetting the second place `v'`, the place `w'`
above it, the supercuspidality at `w'` and the instance at the infinite places; this is
`Langlands.Automorphic.Unramified.restrictedCyclicWeakBaseChangeSupercuspidal_of_cyclicWeakBaseChangeSupercuspidal`
(module `HarrisProposition48ExactStabilizerMultiplicityReductionProof`), and for the TC
forms
`Langlands.Automorphic.Unramified.restrictedCyclicWeakBaseChangeSupercuspidalTC_of_cyclicWeakBaseChangeSupercuspidalTC`
(module `HarrisProposition48ExactStabilizerMultiplicityReductionTCProof`). So a restricted
target, applied to the premises of the target with B5 and to the B5r obtained from its B5,
gives the target with B5. This module states no declaration for that step.

## Obligations of the route

| Obligation | Statement | Proved in the Library by (module) |
|---|---|---|
| validity for the singleton statements | — | `Proposition48Problem.IsAuxiliaryExactStabilizerValid.isAuxiliaryValid` (`HarrisProposition48ExactStabilizerData`) |
| `Q.L` and `D` are CM fields | — | `Langlands.Global.CMRealization.isCMField_of_normalClosure`, `Langlands.Global.CMRealization.isCMField_intermediateField` (`HarrisProposition48MackeyCMProof`) |
| compactness of `AdeleQuotient D` | — | `Langlands.Global.compactSpace_adeleQuotient` (`Langlands.Global.AdeleQuotientCompactProof`) |
| normalization of the child | `Proposition48SingletonChildNormalizationStatement` | `proposition48SingletonChildNormalization` (`HarrisProposition48SingletonChildProof`) |
| transport of the child to `D`, with parameters | `Proposition48MackeyChildTransportStatement` | `proposition48MackeyChildTransport` (`HarrisProposition48MackeyChildTransportProof`) |
| conjugate self-duality over `D` | `ArithmeticComapConjugateSelfDualStatement` | `Langlands.Automorphic.arithmeticComapConjugateSelfDual` (`Langlands.Automorphic.ArithmeticComapConjugateSelfDualProof`) |
| unitarity of `T₀` | `ConjugateSelfDualUnitaryCentralCharacterStatement` | `conjugateSelfDualUnitaryCentralCharacter` (`HarrisConjugateSelfDualUnitaryCentralCharacterProof`) |
| `w₀` and `wc` are the only places of `D` above `v₀` and `conjPlace Q.E v₀`, with `wc = conjPlace D w₀` (`w₀` from the child's lying-over clause) | `Proposition48AuxiliaryStepPlacesStatement` | `proposition48AuxiliaryStepPlaces` (`HarrisProposition48AuxiliaryStepPlacesProof`) |
| supercuspidal component of the class of `T₀` at `w₀` | `ArithmeticComapSupercuspidalComponentStatement` | `Langlands.Automorphic.arithmeticComapSupercuspidalComponent` (`Langlands.Automorphic.ArithmeticComapSupercuspidalComponentProof`) |
| supercuspidal component at the conjugate place `wc` | `ConjugateSelfDualSupercuspidalConjPlaceStatement` | `conjugateSelfDualSupercuspidalConjPlace` (`HarrisConjugateSelfDualSupercuspidalConjPlaceProof`) |
| `v₀ ≠ conjPlace Q.E v₀` | `SplitPlaceNeConjPlaceStatement` | `splitPlaceNeConjPlace` (`HarrisSplitPlaceNeConjPlaceProof`) |
| one presentation of `T₀` supercuspidal at `w₀` and `wc`, with local factors in `uV` | `CuspidalAllLocalIrreduciblePresentationExistenceStatement` | `Langlands.Automorphic.CuspidalOperatorRealization.IsoClass.hasSupercuspidalComponent_iff` and `Langlands.Automorphic.LocalRealization.IsSupercuspidal.of_isoClass_eq` (`Langlands.Automorphic.SupercuspidalComponent`); `Langlands.Automorphic.cuspidalAllLocalIrreduciblePresentationExistence` (`Langlands.Automorphic.CuspidalAllLocalIrreduciblePresentationProof`); `Langlands.Automorphic.CuspidalSpectralPresentation.localComponent_isoClass_eq` (`Langlands.Automorphic.AssociatedPresentationComparison`); `Langlands.Automorphic.CuspidalSpectralPresentation.universeLift` and `Langlands.Automorphic.CuspidalSpectralPresentation.universeLift_localComponent_isoClass` (`Langlands.Automorphic.CuspidalSpectralUniverseLift`) |
| Galois stability of `T₀` | `Proposition48SingletonMackeyGaloisStableTCStatement` | `proposition48SingletonMackeyGaloisStableTC` (`HarrisProposition48SingletonGaloisProof`) |
| unitarity of the descents | `WeakBaseChangeUnitaryCentralCharacterStatement` | `weakBaseChangeUnitaryCentralCharacter` (`HarrisWeakBaseChangeUnitaryCentralCharacterProof`) |
| the permutation identity for the parameters | `Proposition48SingletonInducedParameterStatement` | `proposition48SingletonInducedParameter` (`HarrisProposition48SingletonInducedParameterProof`), with `Langlands.Automorphic.Unramified.complexPlaceParameterTransport_involutive` (`Langlands.Automorphic.Unramified.ComplexPlaceParameterTransportInvolution`) |
| regular highest weight of the descents | `Proposition48InducedParameterRegularHighestWeightStatement` | interface 1, not proved in this module |
| `r + 1 = n` | — | `Langlands.Automorphic.CuspidalOperatorRealization.IsoClass.IsWeakAutomorphicInductionOf.rank_eq` (`Langlands.Automorphic.WeakAutomorphicInduction`) |
| the descent step | `Proposition48MultiplicitySingletonDescentSelectionTCStatement` | interface 2, not proved in this module |
| regular algebraicity of the selected descent | — | `Langlands.Automorphic.CuspidalOperatorRealization.IsoClass.HasRegularHighestWeight.isRegularAlgebraic` (`Langlands.Automorphic.RegularHighestWeight`) |
| conjugate self-duality of the selected descent | `WeakInductionConjugateInverseSelfDualTCStatement` | `weakInductionConjugateInverseSelfDualTC` (`HarrisWeakInductionConjugateSelfDualTCProof`) |
| rigidity, TC form (general form, and the premise of the Galois stability and of the descent step) | `CuspidalSpectralRigidityTCStatement` | `Langlands.Automorphic.Unramified.cuspidalSpectralRigidityTC` (`Langlands.Automorphic.Unramified.CuspidalSpectralRigidityTCProof`) |
| isobaric invariance, TC form (general form) | `Proposition48IsobaricInvarianceTCStatement` | `proposition48IsobaricInvarianceTC` (`HarrisProposition48IsobaricInvarianceTCProof`) |
| B1 TC from B1 (general form) | `CyclicStableDescentTCStatement` | forgetting an instance; no declaration |
| `[IsUnramifiedAtInfinitePlaces Q.E D]`, for B5r TC from B5r (general form) | — | Mathlib `NumberField.InfinitePlace.isUnramified_iff` |
| B5r from B5 (targets with B5) | `RestrictedCyclicWeakBaseChangeSupercuspidalStatement` and its TC form | `Langlands.Automorphic.Unramified.restrictedCyclicWeakBaseChangeSupercuspidal_of_cyclicWeakBaseChangeSupercuspidal` (`HarrisProposition48ExactStabilizerMultiplicityReductionProof`), `Langlands.Automorphic.Unramified.restrictedCyclicWeakBaseChangeSupercuspidalTC_of_cyclicWeakBaseChangeSupercuspidalTC` (`HarrisProposition48ExactStabilizerMultiplicityReductionTCProof`) |

Modules without a prefix are in `Langlands.Global.Arithmetic`, and the proved declarations
without a prefix are in `Langlands.Global.Harris`. So are the statements of the second
column, except `ArithmeticComapConjugateSelfDualStatement`,
`ArithmeticComapSupercuspidalComponentStatement` and
`CuspidalAllLocalIrreduciblePresentationExistenceStatement` (namespace
`Langlands.Automorphic`) and `CuspidalSpectralRigidityTCStatement`,
`CyclicStableDescentTCStatement` and `RestrictedCyclicWeakBaseChangeSupercuspidalStatement`
(namespace `Langlands.Automorphic.Unramified`). Lean fixes the universe parameters of the
proved statements by unification.

Neither interface involves condition (4.12). Interface 1 has no validity hypothesis, and
interface 2 assumes the published one-place validity `Q.IsAuxiliaryValid`, which
exact-stabilizer validity implies.

## Sources

- M. Harris, *The local Langlands conjecture for `GL(n)` over a `p`-adic field, `n < p`*,
  Invent. Math. 134 (1998), 177–210, registered `harris-1998-local-langlands`:
  Proposition 4.8 (statement, printed p.201) and its proof (printed pp.201–203): the Galois
  invariance of the restricted family by strong multiplicity one on p.202, and the singleton
  case on p.203, which concludes "by applying the argument used to prove Lemma 1.6"; the
  proof of Lemma 1.6, printed pp.188–189, for the descent and the infinity type of a
  descent; condition (4.12), in the proof of Lemma 4.7, printed p.204.
- G. Henniart, *Sur la conjecture de Langlands locale pour `GL_n`*, J. Théor. Nombres
  Bordeaux 13 (2001), 167–187, registered `henniart-2001-langlands-locale-gln-jtnb`: §5.5
  (printed pp.178–179; the theorem of Clozel and Kottwitz with multiplicity) and §§5.9–5.12
  (printed pp.180–182; the descent step).
- Plan note, registered `operator-external-inputs-plan-2026-11-16`,
  `external-inputs-plan.tex`: Section 2.2, B1, B5 and B7 (TeX lines 192, 196 and 199);
  Section 4.8, Remark 4.2 (lines 859–894), with claim (3) (lines 870–871, proof line 880)
  and its use in the singleton case (line 890); the singleton branch (line 909); the
  infinity type (lines 910–912).

The reductions are derived statements, not clauses of Harris. Following the plan note's
Remark 4.2 (Proposition 4.8 under condition (4.12) without Theorem 1.7), the selected descent
is supercuspidal at the auxiliary place by claim (3) for a fibre with one element. The note
calls this local step B5 (line 909): at a place `v` with a single place `w` above it, a
unitary cuspidal class whose cuspidal weak base change is supercuspidal at `w` is
supercuspidal at `v` (line 196). The targets do not assume B5 itself but its restricted
two-place form B5r (`RestrictedCyclicWeakBaseChangeSupercuspidalStatement`, or its TC form),
which implements the singleton case of claim (3): to the hypotheses of B5 it adds a second
finite place `v' ≠ v`, with a single place `w'` above it, at which the same presentation of
the base change is supercuspidal, and in the general form it assumes that `E/F` is
unramified at the infinite places. The route applies B5r at the auxiliary place, with its
conjugate as the second place, and again with the two places exchanged. B5 implies B5r (see
"Relation to the targets with B5" above). As in the proof of Harris's Lemma 1.6, the
infinity type of a descent is read off the archimedean compatibility of base change
(restricted B7(1); plan note, lines 910–912); interface 1 turns the resulting induced
parameters into regular highest weight.
