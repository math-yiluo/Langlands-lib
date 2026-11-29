# The decomposition of an anisotropic quintic maximal torus in type `E_8`

Module: `Langlands.GroupScheme.Rational.TypeE8QuinticAnisotropicTorusDecompositionProof`.

The module proves two propositions stated in other modules:

- `typeE8QuinticAnisotropicTorusDecomposition` proves
  `TypeE8QuinticAnisotropicTorusDecompositionStatement`
  (module `Rational/TypeE8QuinticAnisotropicTorusDecomposition`);
- `typeE8QuinticAnisotropicTorusCocycle` proves
  `TypeE8QuinticAnisotropicTorusCocycleStatement`
  (module `Rational/TypeE8QuinticAnisotropicTorusStatement`), which is
  Platonov–Rapinchuk, Proposition 6.25.

## Setting

`F` is a field of characteristic zero, `G` a simply connected absolutely almost-simple group
over `F` whose Tits index data `d` are numbered by the Cartan matrix of type `E_8`, `L/F` a
Galois extension of degree `5`, and `i : T ⟶ G` a maximal torus which is anisotropic over `F`
and split over `L`. The decomposition statement asserts that there are finitely many
commutative group schemes `S k` over `F`, homomorphisms `θ k : S k ⟶ T` and
`s k : T ⟶ S k` with `∑ k, s k ≫ θ k = 𝟙 T`, and closed subgroups `j k : D k ⟶ G`,
normalized by `T`, simply connected and absolutely almost simple of type `A_4`, through which
`θ k ≫ i` factors. The Markdown pages of the two modules named above explain the notation.

## Auxiliary results

All three are in the namespace `TypeE8QuinticAnisotropicTorusDecompositionProof`.

- `pairing_symmetric_of_base`: if `P` is a reduced root datum with a base `b` and
  `P.pairing i j = P.pairing j i` for all `i`, `j` in the support of `b`, then the same holds
  for all root indices `i`, `j`. Every root is obtained from a simple root by simple
  reflections (`RootPairing.Base.induction_reflect`), and the symmetry is preserved by a
  reflection: by `pairing_reflectionPerm_left`,
  `⟨s_a x, y⟩ = ⟨x, y⟩ − ⟨x, a⟩⟨a, y⟩`, and `⟨y, s_a x⟩ = ⟨y, x⟩ − ⟨y, a⟩⟨a, x⟩` by
  Mathlib's `RootPairing.pairing_reflectionPerm`. The induction is run twice: first with the
  second index simple, then in general.
- `cartanMatrix_E8_symm`: `CartanMatrix.E 8` is a symmetric matrix (by evaluation).
- `exists_typeE8_numbering_of_splitPinning`: if `d` is numbered by the Cartan matrix of type
  `E_8` and `L/F` is separable, then every split pinning `p` of the base change `G_L` has a
  numbering `r : p.base.support ≃ Fin 8` of its simple roots with
  `p.rootDatum.pairing a c = CartanMatrix.E 8 (r a) (r c)`. Both `p` and the pinning of `d`
  are base-changed to a separable closure of `F` containing `L`, where
  `SplitPinning.exists_rootDatumEquiv_base_of_iso` (module
  `Reductive/TitsIndexCartanIsoComparison`) compares them by an equivalence of root data
  carrying base to base.

## Proof of the decomposition

1. *Root datum.* `G_L` is simply connected (`isSimplyConnectedFieldExtension`), so connected
   reductive, and `i_L : T_L ⟶ G_L` is a maximal torus (`maximalTorusBaseChange`), split by
   hypothesis. `rootDatumExistence` gives a reduced root datum `P` of `i_L` indexed by a
   finite type `J`.
2. *Symmetry.* `splitPinningExistence` gives a split pinning `p` of `G_L`. Its simple roots
   are numbered by the Cartan matrix of type `E_8`
   (`exists_typeE8_numbering_of_splitPinning`), which is symmetric, so the pairing of
   `p.rootDatum` is symmetric (`pairing_symmetric_of_base`). The root data `P` and
   `p.rootDatum` of the two split maximal tori of `G_L` are equivalent
   (`nonempty_rootDatumEquiv_of_iso`, module `Reductive/RootDatumFieldComparison`), and an
   equivalence preserves pairings, so `P.pairing x y = P.pairing y x` for all `x`, `y`.
3. *Subgroups.* For each root index `a : J`,
   `IsRootDatumOf.exists_quinticRootOrbit_typeA4Subgroup` (module
   `Rational/AnisotropicQuinticRootSubgroup`) gives a closed subgroup `j a : D a ⟶ G`,
   simply connected and absolutely almost simple of type `A_4` and normalized by `T`, and a
   closed subgroup `θ a : S a ⟶ T`, split over `L`, with `θ a ≫ i` factoring through `j a`,
   such that the image of the cocharacter lattice of `(S a)_L` in that of `T_L` is the span
   of the coroots of the Galois orbit of `a`. This is the subgroup `G(α)` of the source with
   its torus `T(α)`.
4. *Spanning.* The orbit of `a` contains `a` (the identity of the Galois group acts
   trivially, `IsRootDatumOf.galoisRootIndexAction`), so the sum over `a` of these images
   contains every coroot. The coroots span the cocharacter lattice because `G_L` is simply
   connected (`splitSimplyConnectedCorootSpan`, module `SimplyConnected/SplitNecessity`).
5. *Sections.* `AnisotropicQuinticTorusSections.exists_sum_comp_eq_id` (module
   `Rational/AnisotropicQuinticTorusSections`) gives `s a : T ⟶ S a` with
   `∑ a, s a ≫ θ a = 𝟙 T`. This step takes the place of Lemma 6.37 in the source.
6. The family indexed by `J` is reindexed by `Fin (Fintype.card J)`.

## Proposition 6.25

`typeE8QuinticAnisotropicTorusCocycle` applies
`typeE8QuinticAnisotropicTorusCocycle_of_decomposition` (module
`Rational/TypeE8QuinticAnisotropicTorusDecomposition`) to the decomposition.

## Source

Platonov–Rapinchuk, *Algebraic Groups and Number Theory*, Section 6.8, Proposition 6.25 and
its proof, printed pp. 394–396 (one-based PDF pp. 404–406). The source obtains the
generation of the cohomology of `T` by that of the tori `T(α)` from Lemma 6.37; the proof
here uses sections of tori instead.
