# Uniqueness of the Weil side of a weak association from weak-equivalence rigidity

This statement module defines one proposition,
`Langlands.ClassFieldTheory.Global.RelativeWeilGroup.AssociatedRepresentationUniquenessReductionStatement`,
with five independent universe parameters: `u` for the number fields, `uV`
and `uW` for the carriers of the two Weil-side representations, and `uP` and
`uQ` for the cuspidal spectral presentations that witness the two
associations. It states an implication and proves nothing.

## The statement

`AssociatedRepresentationUniquenessReductionStatement.{u, uV, uW, uP, uQ}` is
the implication

- `WeakEquivalenceRigidityStatement.{u, uV, uW}`
- implies `AssociatedRepresentationUniquenessStatement.{u, uV, uW, uP, uQ}`.

Both are published statements of the module
`Langlands.Automorphic.AssociatedUniquenessStatement`.

- The premise is the variant of the Chebotarev density theorem for the
  relative Weil group `W_{E/F} = RelativeWeilGroup c F E` of an arithmetic
  class family `c`: two continuous semisimple finite-dimensional complex
  representations `S`, `S'` of `W_{E/F}` that are weakly equivalent
  (`IsWeaklyEquivalent S S'`: at almost every finite place of `F` both match
  one common unramified Euler polynomial along every local map) are
  equivalent.
- The conclusion: for an arithmetic class family `c`, number fields `F`, `E`
  with `E/F` Galois and `[CompactSpace (AdeleQuotient F)]`, an actual cuspidal
  class `π` of `GL_{r+1}` over `F`, and semisimple representations `S`, `S'`
  of `W_{E/F}` with `IsWeaklyAssociatedClass.{u, uV, uP} S π` and
  `IsWeaklyAssociatedClass.{u, uW, uQ} S' π`, there is an equivalence
  `FiniteRepresentation.Equiv S S'`.

The premise and the conclusion are two of the three conjuncts of
`AssociatedUniquenessStatement`. Item 7 of the page of that module explains
that the conclusion follows from the premise once two presentations of one
cuspidal class are known to have equal spectra at almost every place.

## Mathematical route

The module `Langlands.Automorphic.AssociatedPresentationSpectrum` proves that
comparison: `CuspidalSpectralPresentation.spectralSystem_sameEulerPolynomials`
says that the spectral systems of two presentations of one actual cuspidal
realization, in independent universes, have equal Euler polynomials at every
place outside both exceptional sets, and `IsWeaklyAssociatedClass.presentation`
deduces that a representation weakly associated with the class is weakly
associated with the spectral system of every presentation of a representative.
So `S` and `S'` are weakly associated with one spectral system, hence weakly
equivalent (`IsWeaklyEquivalent.of_isWeaklyAssociated`); they are continuous,
since weak association includes continuity, and semisimple by hypothesis, so
the premise makes them equivalent. This module states the implication and does
not prove it.

## Source

G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur un
corps p-adique*, Invent. Math. 139 (2000), 439–455,
`henniart-2000-simple-proof`, SHA-256
`be283c3e8187f1eed365537c72379c3e06e7791756954c2ac783c6beea2979de`.
Section 2.2, printed p. 444 (PDF p. 6): if an automorphic representation `Π`
is fixed, there is, up to isomorphism, at most one continuous semisimple
representation `S` of degree `n` of the Weil group associated with `Π`;
Henniart calls this one of the variants of the Chebotarev density theorem.
The premise is that variant, stated for two representations directly; the
conclusion is its consequence for two representations associated with one
cuspidal class. The splitting into these two statements is the Library's
formulation, described in the page of
`Langlands.Automorphic.AssociatedUniquenessStatement`; the implication itself
is not a separately printed theorem.
