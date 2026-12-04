# Two implications concluding the cyclic base change comparison for unitary supports

Module `Langlands.Automorphic.Unramified.CyclicBaseChangeUnitarySupportComparisonReductionStatement`,
namespace `Langlands.Automorphic.IsobaricData`. The module contains two proposition
definitions. Each is an implication whose conclusion is
`CyclicBaseChangeUnitarySupportComparisonStatement` (module
`Langlands.Automorphic.Unramified.CyclicBaseChangeUnitarySupportComparisonStatement`):

```lean
Langlands.Automorphic.IsobaricData.CyclicBaseChangeUnitarySupportComparisonFromLiftStatement.{uK, uV, uP} : Prop
Langlands.Automorphic.IsobaricData.CyclicBaseChangeUnitarySupportComparisonFromStrongSupportStatement.{uK, uV, uF, uE, uP, uQ} : Prop
```

| Declaration | Hypotheses | Conclusion |
| --- | --- | --- |
| `CyclicBaseChangeUnitarySupportComparisonFromLiftStatement` | `TraceFormula.CuspidalCyclicBaseChangeLiftAnyDegreeStatement.{0, 0, 0}` and `Unramified.IsobaricWeakBaseChangeLocalSupportStatement.{uK, uV, 0, 0, uP, uP}` | `CyclicBaseChangeUnitarySupportComparisonStatement.{uK, uV, 0, 0, uP, uP}` |
| `CyclicBaseChangeUnitarySupportComparisonFromStrongSupportStatement` | `Unramified.CyclicStrongBaseChangeSupportStatement.{uK, uV, uF, uE, uP, uQ}` | `CyclicBaseChangeUnitarySupportComparisonStatement.{uK, uV, uF, uE, uP, uQ}` |

Both are implications between propositions that the Library states as definitions. This
module states the two implications and proves neither of them; it proves no hypothesis and
not the conclusion. The two definitions are independent: neither refers to the other.

## The common conclusion

`CyclicBaseChangeUnitarySupportComparisonStatement.{uK, uV, uF, uE, uP, uQ}` is clause N′ of
`Unramified.CyclicStrongBaseChangeSupportStatement`, in the lattice form of
`CyclicBaseChangeLocalSupportComparisonStatement`, for local supports all of whose classes are
unitary. Its data are a prime `p`, a cyclic prime-degree step `S : CyclicPrimeStep.{uK} p` of
p-adic fields, a weak cyclic base change `Ch : CyclicBaseChangeMap.{uK, uV} S`
(`IsWeakCyclicBaseChange S Ch`) certified by σ-lifts
(`BaseChange.IsSigmaLiftOnSupercuspidals S.embedding Ch σ` for every `σ ≠ 1`), a cyclic
extension `E/F` of number fields (`F : Type uF`, `E : Type uE`) of degree `S.degree`,
unramified at the infinite places, with compact adele quotients, unitary isobaric data `DF`
over `F` and `DE` over `E` with `IsWeakBaseChangeOf.{uF, uE, uP, uQ} DE DF`, a finite place
`v` of `F` with a unique place `w` above it, identifications `αF`, `αE` of `S.base` and
`S.top` with the completions at `v` and `w` commuting with the completion map, and local
supercuspidal supports `sF` of `DF` at `v` and `sE` of `DE` at `w` all of whose classes are
unitary (`IsUnitarySupport`). It concludes

```lean
cyclicBaseChangeLatticeMap S Ch (localSupportLattice S.base sF) =
  localSupportLattice S.top sE
```

that is, `sE` is the multiset `sF.bind (fun x => Ch x.1 x.2)`. See the page of that statement
for the hypotheses in detail.

## `CyclicBaseChangeUnitarySupportComparisonFromLiftStatement`

### The implication in words

Suppose that

1. every cuspidal representation of `GL_{r+1}` over a number field, with unitary central
   character, irreducible admissible local components and supercuspidal components at two
   distinct finite places that split with cyclic shift action, has a cuspidal cyclic lift
   along every cyclic extension whose infinite places split with cyclic shift action
   (`TraceFormula.CuspidalCyclicBaseChangeLiftAnyDegreeStatement`, module
   `Langlands.TraceFormula.CuspidalCyclicBaseChangeLiftAnyDegreeStatement`); its conclusions
   include unitarity of the central character of the lift, arithmetic weak base change, and,
   at a finite place with a single place above it, that the upper component is a σ-lift of
   the lower one; and
2. at a finite place with a single place above it, equal supports of two unitary isobaric
   data over `F` give equal supports of any two unitary weak base changes of them over `E`,
   when all four supports consist of unitary classes
   (`Unramified.IsobaricWeakBaseChangeLocalSupportStatement`, module
   `Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeLocalSupportStatement`).

Then clause N′ holds for unitary supports, for number fields `F` and `E` in `Type` and
spectral presentations over both fields in one universe `uP`: the lattice map of a σ-lift
certified weak cyclic base change `Ch` sends the lattice element of `sF` to that of `sE`.

### Universe parameters

The declaration has three universe parameters, `uK uV uP`. In the conclusion
`CyclicBaseChangeUnitarySupportComparisonStatement.{uK, uV, 0, 0, uP, uP}`:

- `uK` is the universe of the p-adic fields `S.base` and `S.top`, and `uV` that of the
  supercuspidal classes in the supports `sF` and `sE` (the attached local representations
  have carriers in `max uK uV`);
- the number fields `F` and `E` are in `Type` (universe `0`);
- the spectral presentations attached to `DF` and to `DE` (in `IsWeakBaseChangeOf` and in
  the two support relations) are both in universe `uP`.

The comparison of supports is used at the universes of the conclusion,
`IsobaricWeakBaseChangeLocalSupportStatement.{uK, uV, 0, 0, uP, uP}`: it is applied over the
fields `F` and `E` of the conclusion, to `DF`, `DE` and to auxiliary isobaric data over the
same fields, with the local fields `S.base`, `S.top` and the identifications `αF`, `αE` of
the conclusion, so its six universe parameters are those of the conclusion.

The cuspidal lift is taken at `CuspidalCyclicBaseChangeLiftAnyDegreeStatement.{0, 0, 0}`. Its
three universe parameters are the common universe of the two number fields `K` and `L` and the
universes of the spectral presentations of the lower and of the upper cuspidal
representation. The intended proof applies the lift to auxiliary cuspidal classes over `F`
and `E` themselves, so the universe of its fields is that of `F` and `E`, here `Type`. These
auxiliary classes are built with presentations in universe `0`: a cuspidal presentation with
prescribed supercuspidal components, as given by
`BaseChange.prescribedSupercuspidalsInCuspidalPresentation` (module
`Langlands.BaseChange.PrescribedSupercuspidalsInCuspidalPresentation`), has its local factors
in the universe of the field. Their lifts are taken with presentations in universe `0` as
well. The auxiliary classes and their lifts are compared with the given data `DF` and `DE`
at universe `uP` through universe lifts of presentations
(`CuspidalSpectralPresentation.universeLift`, module
`Langlands.Automorphic.CuspidalSpectralUniverseLift`, which raises the universe of the local
factors from `0` to `max 0 uP = uP`), on both sides. The implication thus concludes the case
`uF = uE = 0`, `uQ = uP` of `CyclicBaseChangeUnitarySupportComparisonStatement` and says
nothing about the other universe parameters.

### Origin

The implication is derived, not taken from a source. It is the route by which the unitary
case of clause N′ is reached without Arthur–Clozel, Theorem III.5.1, which rests on the
comparison of the discrete parts of two trace formulas. The intended derivation follows the
section *Relation to the strong statement* of the page of
`CyclicBaseChangeUnitarySupportComparisonStatement`:

1. *Realization of the lower support.* For each occurrence `⟨k, ρ⟩` of `sF`, a unitary
   supercuspidal class of `GL_{k+1}(S.base)`, choose a cuspidal class over `F` with unitary
   central character, irreducible admissible local components, component at `v` corresponding
   to `ρ` through `αF`, and supercuspidal components at two distinct finite places that split
   in `E` with cyclic shift action. The globalization of supercuspidal representations
   (`TraceFormula.generalLinearSupercuspidalGlobalization`, used through
   `BaseChange.prescribedSupercuspidalsInCuspidalPresentation`) gives such a class whose
   component at `v` is an unramified twist of `ρ`; since the central character of `ρ` is
   unitary, twists by powers of the idele norm make the central character unitary and remove
   the twist at `v`. The split places exist by `TraceFormula.exists_cyclicShiftSplit_finite`.
2. *Cuspidal lift.* Every infinite place of `F` splits in `E` with cyclic shift action
   (`TraceFormula.unramifiedInfiniteCyclicSplit`, from `IsUnramifiedAtInfinitePlaces F E`).
   The cuspidal cyclic lift then gives a cuspidal class over `E` with unitary central
   character, which is an arithmetic weak base change of the class over `F`, and whose
   component at `w`, pulled back along the completion maps, is a σ-lift of the component at
   `v`.
3. *Identification of the upper component.* The certification of `Ch` by σ-lifts, at the
   element of `Gal(S.top/S.base)` corresponding to a generator of `Gal(E/F)`, gives a σ-lift
   of `ρ` with supercuspidal support `Ch k ρ`. Two σ-lifts of `ρ` are isomorphic
   (Henniart–Lemaire, II.2.9, Remarque (2)), so the component at `w` of the lift has
   supercuspidal support `Ch k ρ`. All classes of `Ch k ρ` are unitary, by the argument of
   the paragraph *Weak cyclic base change* of the page of the conclusion, which uses
   `IsWeakCyclicBaseChange S Ch` and the unitary central character of the lift.
4. *Comparison of the sums.* The isobaric sum `B` of the chosen classes over `F` and the sum
   `D` of their lifts over `E` are unitary, `D` is a weak base change of `B`
   (`isWeakBaseChangeOf_ofCuspidal_iff`, `IsWeakBaseChangeOf.add`,
   `isWeakBaseChangeOf_zero`), `B` has support `sF` at `v` and `D` has support
   `sF.bind (fun x => Ch x.1 x.2)` at `w`. The comparison of local supports, applied to
   `DF`, `B` below and `DE`, `D` above with the equal lower supports `sF`, `sF`, gives
   `sE = sF.bind (fun x => Ch x.1 x.2)`, and `localSupportLattice_bind` turns this equality
   into the lattice identity.

This file does not check the derivation.

## `CyclicBaseChangeUnitarySupportComparisonFromStrongSupportStatement`

### The implication in words

The strong cyclic support statement implies clause N′ for unitary supports: if the four
clauses N′, S, C and R of `Unramified.CyclicStrongBaseChangeSupportStatement` hold, then for
all data as in *The common conclusion* the lattice map of `Ch` sends the lattice element of
`sF` to that of `sE`.

### Universe parameters

The declaration has the six universe parameters of both sides, in their order: `uK` for the
p-adic fields of the local steps, `uV` for the supercuspidal classes, `uF` and `uE` for the
number fields `F` and `E`, and `uP` and `uQ` for the spectral presentations over `F` and
over `E`. Hypothesis and conclusion are taken at the same parameters.

### Origin

The implication is derived. It records that `CyclicBaseChangeUnitarySupportComparisonStatement`
is clause N′ of `Unramified.CyclicStrongBaseChangeSupportStatement`, the support form of
Arthur–Clozel, Theorem III.5.1, restricted to unitary supports, with hypotheses added: the
weak cyclic base change `IsWeakCyclicBaseChange S Ch`, the instance
`IsUnramifiedAtInfinitePlaces F E` and the two `IsUnitarySupport` hypotheses. Clause N′ gives
`sF.bind (fun x => Ch x.1 x.2)` as a support of `DE` at `w`, and the lattice form compares it
with an arbitrary support `sE`. The Library proves this comparison without the added
hypotheses: the theorem `cyclicBaseChangeLatticeMap_localSupport` (module
`Langlands.Automorphic.Unramified.CyclicBaseChangeLocalSupportComparison`) proves
`CyclicBaseChangeLocalSupportComparisonStatement`, whose hypothesis is the strong cyclic
support statement at the same universe parameters. The present implication asks for the
same conclusion under more hypotheses. This file proves neither the strong statement nor the
conclusion.

## Sources

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
  Trace Formula*, Ann. of Math. Studies 120 (1989), source `arthur-clozel-1989-base-change`:
  Chapter III, Theorem 5.1, printed pp. 212–213 (PDF pp. 226–227), the strong lifting
  theorem whose support form is `CyclicStrongBaseChangeSupportStatement`; Chapter I, §6.3,
  printed pp. 54–57, and Chapter III, Theorem 3.1, printed p. 201, cited by
  `CuspidalCyclicBaseChangeLiftAnyDegreeStatement` for the cuspidal lift.
- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. SMF 124 (2011), source
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`: II.2.7,
  Définition, printed p. 67, the σ-lift; II.2.9, Remarque (2), printed p. 70, its uniqueness
  up to isomorphism.
- A. V. Zelevinsky, *Induced representations of reductive p-adic groups II. On irreducible
  representations of GL(n)*, Ann. Sci. ENS 13 (1980), source `zelevinsky-1980-induced-ii`,
  Proposition 1.10, printed p. 174: existence and uniqueness of the supercuspidal support,
  used in the support relation `IsobaricData.HasLocalSupercuspidalSupport`.
