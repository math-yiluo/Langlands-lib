# Global inputs for finite-image cyclic base-change compatibility

The module
`Langlands.Correspondence.HenniartCandidateFiniteImageBaseChangeGlobalReductionStatement`
defines one proposition,
`Langlands.Henniart.CandidateFiniteImageBaseChangeGlobalReductionStatement.{uK, uW, uV, uP}`,
and proves nothing. It is the implication from seven named global inputs to
`Langlands.Henniart.CandidateFiniteImageBaseChangeCompatibilityReductionStatement.{uK, uW, uV}`
(module `Langlands.Correspondence.HenniartCandidateBaseChangeFiniteImageReductionStatement`).

## The conclusion

`CandidateFiniteImageBaseChangeCompatibilityReductionStatement` assumes
`CandidateExistenceStatement` and asserts
`IsCandidateBaseChangeCompatibleOnFiniteImage S Ch` for every cyclic step `S`
of prime degree of p-adic fields, from the base field `S.base` to the top field
`S.top`, and every weak cyclic base change `Ch` of `S` certified by σ-lifts on
supercuspidal classes for every `σ ≠ 1`.

That predicate concerns an irreducible Weil class `σ` over `S.base` of
dimension `k + 1`, represented by a unitary class factoring through a finite
quotient of the absolute Galois group of `S.base`, and a decomposition `m` of
its restriction to the Weil group of `S.top` into irreducible classes. It also
takes two rank hypotheses, both instances of `StableMap.StableExistsAt` (module
`Langlands.Correspondence.HenniartStableMapStatement`: every unitary
irreducible class of the given dimension that factors through a finite quotient
has a stable image):

- `hL : StableExistsAt S.base k.succPNat`, over the base field in the
  dimension of `σ`;
- `hm`, giving `StableExistsAt S.top` in the dimension of every member of `m`.

From these, `Extension.rankExtension` is Henniart's extension of the stable
images in one rank (Henniart (2000), §4.4). The predicate then asserts

```text
Ch k (Extension.rankExtension S.base hL σ) =
  m.pmap (fun τ h => ⟨τ.1, Extension.rankExtension S.top h τ.2⟩) hm
```

This equation compares supercuspidal classes with their ranks and
multiplicities. Thus `Ch` sends the image of `σ` to the multiset of the images
of the restriction constituents.

## The inputs

They are the hypotheses of
`Langlands.Henniart.CertifiedCandidatePairGlobalizationTCStatement`, in the
same order and at the same universe levels (that module's Markdown describes
each of them):

1. `Langlands.Global.Harris.Proposition48ExactStabilizerStatement.{uK, 0, 0, 0, uP}`:
   Harris (1998), Proposition 4.8, for data with exact stabilizer;
2. `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.AssociatedSupercuspidalInductionTCStatement.{0, uW, uP, uP}`:
   Henniart (2000), Théorème 2.4, totally complex base;
3. `Langlands.Global.PoleComparison.RelativeCertifiedPoleComparisonsTCStatement.{0, uW, uP}`:
   Henniart (2000), Corollaire 2.4 and Lemme 2.8, totally complex base;
4. `Langlands.Global.PoleComparison.HenniartCompositeMapTCStatement.{0, uK, uW, uP, uW}`:
   Henniart (2000), 3.8, totally complex base;
5. `Langlands.BaseChange.SigmaLiftUniquenessStatement.{uK, uK, uV, max uK uV, max uK uV}`:
   Henniart–Lemaire (2011), II.2.9, Remarque (2);
6. `Langlands.Automorphic.Unramified.CyclicStrongBaseChangeSupportStatement.{uK, uV, 0, 0, uP, uP}`:
   Arthur–Clozel (1989), Chapter III, Theorem 5.1, in support form;
7. `Langlands.Global.HenniartMonomialCyclicTransferStatement.{uW, uP}`: the
   monomial cyclic transfer, a derived statement traced in its Markdown to
   Henniart (2000), §§2.2 and 3.4, the proof of Harris (1998), Proposition 4.8,
   and Arthur–Clozel (1989), Chapter III, Theorem 4.2.

## Origin

The implication is not a statement of the literature. It composes two steps.
The global step, `CertifiedCandidatePairGlobalizationTCStatement`, produces
for each pair of finite quotients a pair of candidates compatible with `Ch`; it
is the relative version, for the two ends of a cyclic step at once, of the
construction of candidates in Henniart (2000), §§3.3–3.8 and 4.1. The local
step, `CandidatePairFiniteImageReductionStatement` (module
`Langlands.Correspondence.HenniartCandidatePairBaseChangeStatement`), evaluates
on such a pair the stable images of Henniart (2000), §§4.1–4.4.

A stable image is not the common value of all candidates. Henniart's
Théorème 4.2(a) asserts independence of the choices only for extensions that
contain a bound depending on the class. Correspondingly,
`StableMap.IsStableImage` requires a finite quotient through which the class
factors at which candidates exist and all send the class to the same value. The
lemma `StableMap.IsStableImage.exists_quotient` (module
`Langlands.Correspondence.HenniartStableImage`) extends this to every candidate
at a finite quotient refining that witnessing quotient.

The Library proves the local step as the theorem
`Langlands.Henniart.candidatePairFiniteImageReduction` (module
`Langlands.Correspondence.HenniartCandidatePairFiniteImageReductionProof`). The
proof applies the compatible pair at two quotients: over the base field, the
witnessing quotient for the stable image of `σ`; over the top field, a common
refinement of the witnessing quotients for the members of `m`. At these
quotients both candidates take the stable values. Under
`CandidateExistenceStatement`, these values coincide with those of
`Extension.rankExtension` on the classes involved. Hence
`CandidateFiniteImageBaseChangeGlobalReductionStatement` follows from
`CertifiedCandidatePairGlobalizationTCStatement` at the same universe levels.

## Universes

`uK` is the universe of the local fields, `uW` that of the Weil representation
carriers, `uV` that of the local automorphic carriers, and `uP` that of the
global presentations. They are independent, and `uP` does not occur in the
conclusion. The number fields of the inputs are in universe `0`.

## Sources

- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field,
  n < p*, Invent. Math. 134 (1998), 177–210 (`harris-1998-local-langlands`):
  Proposition 4.8 and its proof, printed pp. 201–203.
- G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur
  un corps p-adique*, Invent. Math. 139 (2000), 439–455
  (`henniart-2000-simple-proof`): Théorème 2.4 and its Corollaire, printed
  p. 445; Lemme 2.8, printed pp. 447–448; §§3.3–3.8, printed pp. 449–451;
  §§4.1–4.4, printed pp. 452–453.
- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour
  GL_n en caractéristique non nulle*, Mém. SMF 124 (2011)
  (`provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`):
  II.2.9, Proposition and Remarque (2), printed pp. 69–70.
- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced
  Theory of the Trace Formula*, Annals of Mathematics Studies 120 (1989)
  (`arthur-clozel-1989-base-change`): Chapter III, Theorem 4.2, printed
  pp. 202–203, and Theorem 5.1, printed pp. 212–213.
