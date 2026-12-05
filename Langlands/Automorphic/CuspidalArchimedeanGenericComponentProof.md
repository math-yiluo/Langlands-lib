# Generic archimedean components of cuspidal realizations

Module `Langlands.Automorphic.CuspidalArchimedeanGenericComponentProof`. It proves the Library
statement `Langlands.Automorphic.CuspidalArchimedeanGenericComponentStatement` (module
`Langlands.Automorphic.ArchimedeanParameterReduction`) as the theorem
`Langlands.Automorphic.cuspidalArchimedeanGenericComponent`, at the statement's universe
parameter `u` and with no hypotheses. The statement is unchanged.

## Statement

For every number field `F : Type u` with compact adele quotient, every `r : ℕ` and every
actual cuspidal realization `T : CuspidalOperatorRealization F r`, the realization
`T.realization` satisfies `OperatorRealization.HasRealPlaceGenericComponent` at every real
place and `OperatorRealization.HasComplexPlaceGenericComponent` at every complex place. That
is, at a real place `v` the realization contains, through an injective linear map intertwining
the compact and Lie actions at `v`, a `(𝔤𝔩_{r+1}(ℝ), O(r+1))`-module that is irreducible,
admissible and generic in the sense of the Library module
`Langlands.Representation.Archimedean.GKModule`. At a complex place the same holds with
`(𝔤𝔩_{r+1}(ℂ), U(r+1))`.

## Proof

The proof is the single term

```lean
cuspidalArchimedeanGenericComponentBridge cuspidalArchimedeanIrreducibleAdmissibleComponent
  cuspidalArchimedeanWhittakerFunctional
```

It applies three Library theorems, all in the namespace `Langlands.Automorphic`:

- `cuspidalArchimedeanGenericComponentBridge` (module
  `Langlands.Automorphic.CuspidalArchimedeanGenericComponentReduction`) proves
  `CuspidalArchimedeanGenericComponentBridgeStatement`. This is the implication
  `CuspidalArchimedeanIrreducibleAdmissibleComponentStatement →
  CuspidalArchimedeanWhittakerFunctionalStatement →
  CuspidalArchimedeanGenericComponentStatement`. At each infinite place it takes an
  irreducible admissible place-stable subspace of the realization. It shows that this subspace
  is generic by the Whittaker statement and restricts the place actions to it.
- `cuspidalArchimedeanIrreducibleAdmissibleComponent` (module
  `Langlands.Automorphic.PlaceComponentExistence`) proves
  `CuspidalArchimedeanIrreducibleAdmissibleComponentStatement` without hypotheses. Every actual
  cuspidal realization has, at every infinite place, a subspace that is irreducible for the
  place actions there and admissible for the maximal compact subgroup.
- `cuspidalArchimedeanWhittakerFunctional` (module
  `Langlands.Automorphic.CuspidalWhittaker.PlaceWhittaker`) proves
  `CuspidalArchimedeanWhittakerFunctionalStatement` without hypotheses. Every nonzero
  place-stable subspace of a cuspidal operator realization carries a Whittaker functional,
  nonzero on it, for some nondegenerate character.

The three theorems are stated with the same universe parameter `u` as the target, so the
composite has type `CuspidalArchimedeanGenericComponentStatement.{u}`.

## Sources

The mathematics is the genericity of the archimedean components of cuspidal automorphic
representations of `GL_{r+1}`, whose provenance is recorded in the Markdown of the target
statement (`ArchimedeanParameterReduction.md`). The archimedean components are irreducible
admissible by Getz–Hahn, `getz-hahn-2024-automorphic-representations`, Lemma 6.3.6 and
Theorem 6.3.7, pp. 165–166. Genericity comes from the Whittaker expansion and the Iwasawa
decomposition, Getz–Hahn, (11.6) and Theorem 11.3.6, pp. 297–298. The implemented proof uses
only the three Library theorems named above.
