# Restricted supercuspidal descent from the elliptic twisted trace identity

`Langlands.Automorphic.Unramified.restrictedCyclicWeakBaseChangeSupercuspidal_of_ellipticTraceIdentity`
and `restrictedCyclicWeakBaseChangeSupercuspidalTC_of_ellipticTraceIdentity` give the restricted
supercuspidal descent B5r and its totally complex form at all four universes `{uF, uE, uV, uW}`.
They take two hypotheses.

- `TraceFormula.CyclicBaseChangeEllipticTraceIdentityStatement.{uF, uE, uV, uW}` gives the
  elliptic twisted trace identity at a non-split place for a cuspidal weak base change.
  The simple trace formula and its twisted form yield this type of identity in Arthur–Clozel
  1989, Chapter 1, §6.3, and Henniart–Lemaire 2011, II.6.3–II.6.13.
  [Elliptic twisted trace identity](../../TraceFormula/CyclicBaseChangeEllipticTraceIdentityStatement.md).
- `BaseChange.CuspidalSigmaLiftExistenceStatement.{uF, uE, uF, uE}` supplies the local descent
  of σ-stable supercuspidal representations in the form of E2, by the orbit-length-one case
  of Henniart–Lemaire 2011, II.4.12, Remarque.
  [Supercuspidal σ-lift converse](../../BaseChange/CuspidalSigmaLiftExistenceStatement.md).

## Proof of the general form

Let `E/F`, `v ≠ v'`, `w`, `w'`, `S`, `T` and `P` be the data of B5r. Write `ℓ = [E : F]`.
[Exact target](RestrictedCyclicWeakBaseChangeSupercuspidalStatement.md).

1. The Galois group has prime order `ℓ` by Mathlib's `IsGalois.card_aut_eq_finrank`. Any
   nonidentity automorphism `σ` generates it by `mem_zpowers_of_prime_card`.
   `BaseChange.isCyclicAlgebra_of_galois_generator` gives `IsCyclicAlgebra σ ℓ` by identifying
   the fixed field of `σ` with `F`.
   [Cyclic algebra from a Galois generator](CyclicInductionSupercuspidalReduction.md).
2. The weak base change relation gives a spectral system for `S`, which
   `IsoClass.hasSpectralSystem_iff` realizes as a spectral presentation.
   `cuspidalAllLocalIrreduciblePresentationExistence`, using the irreducible admissible finite
   slice and Flath's tensor product theorem, gives a presentation with irreducible admissible
   components. `CuspidalSpectralPresentation.exists_small` realizes it in universe `uV`.
   Call the resulting presentation `D`, with component `π_v` at `v`.
   [Spectral presentation](../CuspidalSpectralPresentation.md),
   [Cuspidal component existence](../CuspidalAllLocalIrreduciblePresentationProof.md),
   [Universe change for cuspidal presentations](../CuspidalPresentationUniverse.md).
3. The global trace identity applied to `σ` and `D` gives `HasEllipticTraceIdentity` for `π_v`
   and the pullback of `Π_w = (P.localComponent w.1).representation` by `tensorComponentMap`.
   The latter is the map on general linear groups induced by evaluating the finite tensor
   map at `w`. The `F_v` structure comes from `CompletionPadic.topologicalData`, and the
   tensor algebra carries its module topology. The `LocalFieldTopology.generalLinear_*`
   and `BaseChange.generalLinear_*_of_finite` lemmas give the `T2Space`,
   `LocallyCompactSpace` and `TotallyDisconnectedSpace` instances for the general linear groups.
   [Completion topology](../../Global/CompletionPadic.md),
   [Local component map](../../TraceFormula/CyclicBaseChangeEllipticTraceIdentityUniverse.md).
4. The equivalence `ε = uniquePlaceTensorEquiv w hw` gives a homeomorphism
   `F_v ⊗_F E ≃ E_w` with the module topologies
   (`isModuleTopology_adicCompletion`, `continuous_uniquePlaceTensorEquiv` and its inverse).
   `uniquePlaceTensorEquiv_congr` identifies `id ⊗ σ` with `σ_w = uniquePlaceCompletionAutEquiv w hw σ`.
   `isCyclicAlgebra_uniquePlace` gives `IsCyclicAlgebra σ_w ℓ`. The homomorphism on general
   linear groups induced by `ε⁻¹` is a right inverse of the component map entrywise.
   Thus the representation on `E_w` is equivalent via the identity linear map to
   the successive pullback. Applying `ellipticTraceIdentity_transport` with `ε⁻¹` gives the
   elliptic twisted trace identity for `π_v` and `Π_w`.
   [Singleton completion](../../Global/AdelicFunctoriality/UniquePlaceTensor.md),
   [Trace identity transport](../../BaseChange/EllipticTraceIdentityTransport.md).
5. `LocalRealization.isSupercuspidal_iff_representation` supplies irreducibility and
   supercuspidality of `Π_w`. The local descent lemma combines E2, the elliptic norm criterion,
   elliptic transfer and `ellipticTraceRigidity` to show that `π_v` is supercuspidal.
   Applying `LocalRealization.isSupercuspidal_iff_representation` in the reverse direction and
   then `IsoClass.hasSupercuspidalComponent_iff` gives
   `IsoClass.HasSupercuspidalComponent S.isoClass v`.
   [Local identification](../../BaseChange/EllipticTraceIdentityLocalDescent.md),
   [Local realization bridge](CyclicInductionSupercuspidalReduction.md),
   [Supercuspidal component](../SupercuspidalComponent.md).

The hypotheses at `v'` enter through the global trace identity. The cyclic cuspidal fibre
statement `CyclicCuspidalFiberStatement` belongs to the trace comparison that produces that
identity. Arthur–Clozel 1989, Chapter III, Theorem 3.1, gives the norm-character twist
conclusion. Henniart–Lemaire 2011, II.6.12, proves the fibre calculation in positive
characteristic using the local factor identity of II.6.11.
[Cyclic cuspidal fibre](CyclicCuspidalFiberStatement.md).

## Totally complex form

Every infinite place of `E` over a totally complex `F` is unramified by Mathlib's
`NumberField.InfinitePlace.isUnramified_iff` and `NumberField.IsTotallyComplex.isComplex`.
This supplies the infinite-place hypothesis of the general form.

## Sources

- J. Arthur and L. Clozel, *Simple algebras, base change, and the advanced theory of the trace
  formula*, Annals of Mathematics Studies 120 (1989), Chapter 1, §6.3, printed pp. 54–57, and
  Chapter III, Theorem 3.1, printed p. 201. The retained source is `arthur-clozel-1989-base-change`,
  SHA-256 `c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. SMF 124 (2011), II.4.12, Remarque, printed p. 97, and
  II.6.3–II.6.13, printed pp. 119–130. The retained source is
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, SHA-256
  `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`.
