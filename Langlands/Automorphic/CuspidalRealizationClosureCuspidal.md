# The closure of a cuspidal realization lies in the cuspidal subspace of `L²([GL_{r+1}])`

The module `Langlands.Automorphic.CuspidalRealizationClosureCuspidal` (namespace
`Langlands.Automorphic.DiscreteHeckeIsolation`) proves the following. Let `F` be a number field
with compact adele quotient and `S` a cuspidal operator realization of `GL_{r+1}` whose forms
descend to the positive rational quotient of the canonical split component. Then the subspace
`V_S = cuspidalRealizationClosure F r S` (the closure of the span of the `L²` classes of the
forms of `S`, module `Langlands.Automorphic.GeneralLinearDiscreteCuspidalHeckeIsolationStatement`)
lies in the canonical almost-everywhere cuspidal subspace
`canonicalFullAEL2CuspidalSubmodule F GL centralSplitTorusCharacter parabolicDynamic hG` of the
canonical `L²([GL_{r+1}])`.

The Library proves separately that `V_S` is irreducible when `S` is trivial on the positive split
centre (`DivisionHeckeClass.isIrreducibleSubrepresentation_cuspidalRealizationClosure`, module
`Langlands.Automorphic.CuspidalRealizationArchimedeanIsotypicProof`). The two results together
make `V_S` an irreducible summand of the cuspidal spectrum.

The proof combines the Library's proved `generalLinearCuspidalRealizationSummand` (Getz–Hahn,
Theorem 9.7.3, on the positive rational quotient) with the identification `canonicalL2Equiv` of
that `L²` with the canonical `L²([GL_{r+1}])`.

## Declarations

- `topologicalClosure_map_linearIsometryEquiv`: the image of a submodule under a linear isometric
  equivalence has as closure the image of its closure.
- `topologicalClosure_map_subtype`: for a closed subspace `S` and a submodule `M` of `S`, the
  closure of the image of `M` in the ambient space is the image of the closure of `M` in `S`.
- `cuspidalRealizationClosure_le_canonicalFullAEL2CuspidalSubmodule`: for
  `hdesc : RealizationSummand.HasPositiveDescent F r (canonicalTorus F GL) (canonicalComponent F GL) S`
  (every form of `S` is the pullback, transported to the matrix model by
  `continuousGeneralLinearEquiv`, of a continuous function on the positive rational quotient),
  `V_S ≤ canonicalFullAEL2CuspidalSubmodule F GL centralSplitTorusCharacter parabolicDynamic hG`.

## Proofs

**Closures.** A linear isometric equivalence is a homeomorphism, so it commutes with closure
(`Homeomorph.image_closure`). The inclusion of a closed subspace is a closed embedding
(`IsClosed.isClosedEmbedding_subtypeVal`, `IsClosedEmbedding.closure_image_eq`).

**Main theorem.** The canonical split component `canonicalComponent F GL` supplies the data
required by `generalLinearCuspidalRealizationSummand`: injectivity of the character restriction,
finiteness of its index, a splitting over a finite type, centrality, and right invariance of Haar
measure on the norm-one subgroup. The parabolic hypothesis is the Library's `parabolicDynamic`.
Applied to `S` and `hdesc`, it gives a closed subspace `P` of the full almost-everywhere cuspidal
subspace `S_c` of `L²` of the positive quotient (closed in `L²`,
`fullAEL2CuspidalClosedSubmodule`), and a linear map `Φ` sending each form to an `L²` class of it,
with the closure of the range of `Φ` equal to `P`.

Two `L²` classes of the same continuous form are equal
(`GeneralLinearCuspidalMultiplicityOne.isGeneralLinearFormClass_unique`). Hence the set of
canonical classes of the forms of `S` is the image under `canonicalL2Equiv` of the range of `Φ`
in `L²`, which is already a subspace. Its closure is the image of the closure of the range of `Φ`
in `S_c`, that is, of `P`, by the two closure lemmas. So `V_S` is the image of `P` under the
inclusion of `S_c` followed by `canonicalL2Equiv`. The inverse image under the canonical isometry
of each of its vectors is a vector of `S_c`, which is the membership criterion
`mem_canonicalFullAEL2CuspidalSubmodule_iff`.
