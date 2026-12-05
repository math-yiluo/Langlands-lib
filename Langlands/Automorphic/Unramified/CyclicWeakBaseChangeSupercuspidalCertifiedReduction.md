# B5 from strong cyclic base change, given the certified local base change

The module proves two propositions in the namespace `Langlands.Automorphic.Unramified`.
[Certified reduction statements](CertifiedStrongBaseChangeSupportReductionStatement.md)

- `cyclicWeakBaseChangeSupercuspidalCertifiedReduction` has type
  `CyclicWeakBaseChangeSupercuspidalCertifiedReductionStatement.{uF, uE, uV, uW}`.
- `cyclicWeakBaseChangeSupercuspidalCertifiedReductionTC` has type
  `CyclicWeakBaseChangeSupercuspidalCertifiedReductionTCStatement.{uF, uE, uV, uW}`.

Both take `Langlands.BaseChange.CertifiedLocalCyclicBaseChangeStatement.{uF, max uF uE}` and
`CyclicStrongBaseChangeSupportStatement.{uF, max uF uE, uF, uE, uV, uW}` as hypotheses. The
certified local hypothesis uses p-adic fields in `uF` and supercuspidal classes in `max uF uE`.
The conclusions are `CyclicWeakBaseChangeSupercuspidalStatement.{uF, uE, uV, uW}` and its
totally complex version `CyclicWeakBaseChangeSupercuspidalTCStatement.{uF, uE, uV, uW}`.
[Certified local base change](../../BaseChange/CertifiedLocalCyclicBaseChangeStatement.md),
[strong base change on support](CyclicStrongBaseChangeSupportStatement.md)

## Proof of the first theorem

The proof takes `E/F` Galois of prime degree, a finite place `v` of `F` with a single place
`w` of `E` above it, and cuspidal realizations `S` over `F` and `T` over `E` of rank `r + 1`.
It uses a presentation `P` of `T` whose component at `w` is supercuspidal, together with
`HasUnitaryCentralCharacter S` and `IsoClass.IsWeakBaseChangeOf T.isoClass S.isoClass`.

1. *The local step and its certified map.* `uniquePlaceCyclicPrimeStep w hw hprime`
   (module `Langlands.Automorphic.Unramified.UniquePlaceCyclicPrimeStep`) is the cyclic step
   `E_w/F_v` of prime degree in `Type uF`, with base `F_v`, top a copy of `E_w`, degree
   `[E : F]` and the compatibility square required by N′. The hypothesis gives a map `Ch` on
   supercuspidal classes with the weak clauses (W1)–(W4) and the σ-lift certification for
   every `σ ≠ 1`. The extension is cyclic because its Galois group has prime order
   (`isCyclic_of_prime_card`), and the proof uses the same fact for `E/F`.
   [The local cyclic step](UniquePlaceCyclicPrimeStep.md)
2. *Unitary singletons.* Let `DF` and `DE` be the `IsobaricData.ofCuspidal` data of `S` and `T`.
   The theorem `hasUnitaryCentralCharacter_of_isWeakBaseChangeOf` ascends the unitary central
   character of `S` to `T` using the unramified power rule. Apply
   `CuspidalOperatorRealization.isUnitarizable_of_hasUnitaryCentralCharacter` to each
   realization and `IsobaricData.isUnitary_ofCuspidal` to each resulting unitary form.
   The weak relation passes to the data by `IsobaricData.isWeakBaseChangeOf_ofCuspidal_iff`.
   [Unitary central character under weak lifting](CyclicWeakBaseChangeComplexPlaceComparisons.md),
   [unitary forms of cuspidal realizations](../CuspidalUnitaryForm.md)
3. *Support downstairs.* The weak base change supplies a presentation of `S`
   (`IsoClass.isWeakBaseChangeOf_isoClass_iff`). By
   `IsobaricData.exists_hasLocalSupercuspidalSupport_ofCuspidal` (module
   `Langlands.Automorphic.PadicLocalComponentSupport`) there are a presentation `Q` of `S` at
   `uV`, irreducible and admissible at every finite place, and a supercuspidal support `s₀` of
   the universe lift `π` of the component of `Q` at `v` to `max uF uE`, with
   `DF.HasLocalSupercuspidalSupport v rfl F_v id sF` for the labels `sF` of `s₀`. The support
   existence lemma uses `cuspidalAllLocalIrreduciblePresentationExistence` to obtain the
   presentation and `Aubert.SupportGrading.exists_isSupercuspidalSupport` to obtain `s₀`.
   [Attached local components](../PadicLocalComponentSupport.md),
   [irreducible local presentations](../CuspidalAllLocalIrreduciblePresentationProof.md)
4. *Support upstairs.* Clause N′ gives
   `DE.HasLocalSupercuspidalSupport w (top) αE (sF.bind Ch)`. Since `DE` is a singleton,
   `IsobaricData.HasLocalSupercuspidalSupport.exists_ofCuspidal` gives an attached local
   component `ρ` of `T.isoClass` at `w` with supercuspidal support `sF.bind Ch`; `ρ` is
   irreducible (`IsSupercuspidalSupport.isIrreducible`).
5. *Comparison with `P`.* The component of `P` at `w` is supercuspidal, so `ρ` is supercuspidal
   (`CuspidalOperatorRealization.IsoClass.isSupercuspidal_of_hasPadicLocalComponent`). By
   uniqueness of supercuspidal supports, every support of `ρ` has one member
   (`card_eq_one_of_isSupercuspidalSupport_of_isSupercuspidal`, module
   `Langlands.Representation.Classification.SupercuspidalSupportSingleton`). Hence
   `sF.bind Ch` has one member.
   [Supercuspidal supports with one member](../../Representation/Classification/SupercuspidalSupportSingleton.md)
6. *Ranks.* By the rank clause of (W1), the ranks of the members of `Ch k π` add up to
   `k + 1`, so `Ch k π` is nonempty. The cardinality of `sF.bind Ch` is the sum over `sF` of
   the cardinalities of the `Ch x`, each at least one, so `sF` has at most one member. It is
   nonempty, since otherwise the bind would be empty. Thus `s₀` is a singleton `{d}`.
7. *Supercuspidality downstairs.* A representation with a singleton support is supercuspidal
   (`isSupercuspidal_of_isSupercuspidalSupport_singleton`), so `π`, and with it the component
   of `Q` at `v` (`SmoothRep.universeLiftEquiv`, `GeneralLinear.isSupercuspidal_of_equiv`), is
   supercuspidal for the canonical topology of `F_v`. `LocalRealization.isSupercuspidal_of_canonical`
   turns this into `(Q.localComponent v).IsSupercuspidal`, which with `Q` witnesses
   `IsoClass.HasSupercuspidalComponent S.isoClass v`.

Of the weak clauses of the certified map, only the rank clause of (W1) is used. The σ-lift
certification is used only through clause N′.

## Proof of the second theorem

The totally complex form of B5 is the general form with `[NumberField.IsTotallyComplex F]`
added, and both reductions use the same instantiation of the premise; the general theorem
applies after forgetting the instance.

## Sources

- J. Arthur and L. Clozel, *Simple algebras, base change, and the advanced theory of the trace
  formula*, Ann. of Math. Studies 120 (1989). Chapter III, Theorem 5.1 (printed pp. 212–213)
  supplies the source of the strong base change hypothesis, specifically clause N′. Chapter III,
  (1.1) and Definition 1.1 (printed p. 199) give the unramified power rule used in step 2.
  Chapter I, §6, Lemmas 6.10 and 6.12 (printed pp. 62 and 66) describe the behavior of local
  base change on supports. Source ID `arthur-clozel-1989-base-change`, SHA-256
  `c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`. PDF pages are 14 more
  than printed pages.
- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. SMF 124 (2011), II.2.7 (printed p. 67, PDF p. 75), gives
  the σ-lift used to certify the local map. Source ID
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, SHA-256
  `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`.
- A. V. Zelevinsky, *Induced representations of reductive p-adic groups II*, Ann. Sci. ENS
  (1980), Proposition 1.10 (printed p. 174, PDF p. 11), gives existence and uniqueness of
  supercuspidal support, used in steps 3, 5 and 7. Source ID `zelevinsky-1980-induced-ii`,
  SHA-256 `663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
- J. Getz and H. Hahn, *An Introduction to Automorphic Representations* (2024), Theorem 5.7.1,
  Lemma 6.3.6 and Theorem 6.3.7, give the Flath tensor-product and finite-slice inputs behind
  the irreducible local presentation in step 3.
  [Irreducible local presentations](../CuspidalAllLocalIrreduciblePresentationProof.md)
