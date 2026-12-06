# Ordered products of chosen segment representations

This module defines ordered products along an enumeration of cuspidal segments for an
arbitrary choice of a representation for each segment, so that the products of the
representations `Z(Δ)` and of the representations `L(Δ)` are two instances of one
notion. The setting is the one of `KPMultisegmentEnumeration`: `G s` is the cocycle
`(K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)` over a nonarchimedean local
field `F`, with local splitting data `D s` and a faithful coefficient character `ε`. The
declarations are in the namespace `Langlands.KazhdanPatterson`.

The source is Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean local field*,
Representation Theory 27 (2023), 1041–1087. Section 7 forms the products
`Z(Δ₁) × ⋯ × Z(Δ_k)` and `L(Δ₁) × ⋯ × L(Δ_k)` as normalized parabolic inductions of
metaplectic tensor products with respect to `(π₁, …, π_k; ω)` (Section 4, (4.8); the
products are `(π₁ × ⋯ × π_k)_ω` of Section 5) and compares them along different
enumerations in Theorem 7.5. The
abstraction over the choice of segment representations is internal to the Library: the
comparison argument uses only the properties collected in
`KPSegmentRepresentationChoice.IsCoherent`, which both choices have.

## Choices of segment representations

`KPSegmentRepresentationChoice hn hA K H c D ε` is the type of relations `R Δ X` between a
cuspidal segment `Δ` (`KPCuspidalSegment`) and a genuine representation `X` of the cover
of `GL_{deg Δ}(F)`.

`KPSegmentRepresentationChoice.IsCoherent R` is the structure with the fields

- `exists_rep`: every segment has a chosen representation;
- `isIrreducible`: chosen representations are irreducible;
- `weaklyEquivalent`: two chosen representations of the same segment are weakly
  equivalent (`IsKPWeaklyEquivalent`);
- `of_support_eq`: if `Δ` and `Γ` have the same support, then any representation
  heterogeneously equal to one chosen for `Δ` is chosen for `Γ`. (Segments with equal
  support have equal degree, so the representation types agree propositionally.)

## Ordered products

`KPMultisegmentOrdering.IsProductOf d R ω P` says that `P` is an ordered product along the
enumeration `d` of degree `r`, at the central character `ω` of the cover of `GL_r(F)`, of
representations chosen by `R`. Either `d` is nonempty and there are representations `π i`
with `R (d.segments i) (π i)`, comparison data `m` for the block Levi cocycle of the segment
shape `d.shape`, and a metaplectic tensor product `τ` of the `π i` at `ω`
(`IsGenuineMetaplecticTensorProduct`) such that `P` is isomorphic to the normalized
induction `kpNormalizedInduction` of `τ` along `d.shape`; or `d` is empty, `P` is
one-dimensional, and the centre acts on `P` by `ω`. These are the two clauses of
`KPMultisegmentOrdering.IsSocleProduct` and `IsCosocleProduct` with the choice left
open.

- `isSocleProduct_iff_isProductOf`: `d.IsSocleProduct ω P` is
  `d.IsProductOf KPCuspidalSegment.IsSocleRepresentation ω P` (definitional).
- `isCosocleProduct_iff_isProductOf`: the same for `IsCosocleProduct` and
  `KPCuspidalSegment.IsHeadRepresentation`.
- `IsProductOf.exists_of_pos`: in positive degree only the first clause can hold, since an
  enumeration of positive degree is nonempty.
- `IsProductOf.hasCentralCharacter`: an ordered product has central character `ω`. In the
  first clause this is `kpInduced_hasCentralCharacter`, applied to the central character
  clause of the metaplectic tensor product.

## Metaplectic tensor products of irreducible factors

These statements hold for a block shape `B` of `r`, irreducible factors `π i`, and the
hypotheses on the pairing used throughout the Library (`H` skew, its radical the `n`-th
powers, the twisted cocycle equal to `torusPairing H c` on the diagonal torus).

- `genuine_of_hasScalarCharacter`: if an irreducible genuine representation has central
  character `ω`, then `ω` takes the value `ε a` at the central lift of each root of unity
  `a`. Proof: compare the two actions of that lift on a nonzero vector.
The next two lemmas assume in addition `NeZero n`, a nonempty shape (`0 < B.length`) of
positive rank (`0 < r`), and comparison data `m₀` whose cochain is identically one
(`∀ g, m₀.cochain g = 1`). They also take comparison data `m`: the metaplectic tensor
product is given (first lemma) or constructed (second lemma) relative to `m`.

- `kpTensor_centralCharacter_values`: the central character `ω` of a metaplectic tensor
  product of the `π i` relative to `m` is genuine, and its value at the lift
  `scalarPowerLift` of `a^n I` is the product of the scalar power values
  `kpScalarPowerValue (π i) a`. Proof: transport the tensor product from `m` to `m₀`
  (`isGenuineMetaplecticTensorProduct_iff_of_comparison`), take its compatibility
  (`centralCharacterCompatible_of_isGenuineMetaplecticTensorProduct`) and translate with
  `kpBlockTensor_compatible_iff_blockScalar`.
- `exists_kpTensor_of_centralCharacter_values`: conversely, a character with these values
  is the central character of a metaplectic tensor product of the `π i` relative to `m`:
  `exists_isGenuineMetaplecticTensorProduct` constructs one relative to `m₀` after the same
  translation, and `isGenuineMetaplecticTensorProduct_iff_of_comparison` transports it to
  `m`.
- `exists_kpTensor_of_shape_eq`: a metaplectic tensor product along `B` is one along an
  equal shape `B'`, for the same factors read position by position, with isomorphic
  normalized inductions. Proof: substitute `B' = B` and change the comparison data with
  `isGenuineMetaplecticTensorProduct_iff_of_comparison`.
- `exists_kpTensor_of_eq_ofPair`: the special case of a shape equal to the two-block shape
  `BlockShape.ofPair p q`, with the factors given as the pair `blockPairFamily X₁ X₂`.

## Existence

`KPMultisegmentOrdering.exists_isProductOf`: let `R` be a coherent choice and `d` an
enumeration of positive degree `r`. Assume a supplied comparison map `m` from the block
Levi cocycle of `d.shape` to the cover of `GL_r(F)` (`NormalizedTwoCocycle.MapData` along
`d.shape.leviEmbedding F`). Assume also the pairing hypotheses: `H` is skew, its radical
is the `n`-th powers, and the twisted cocycle equals `torusPairing H c` on the diagonal
torus. Then `d` has an ordered product `P` for some central character `ω`. Proof: choose
`π i` with `R (d.segments i) (π i)`; they are irreducible. With `m` and the pairing
hypotheses, `exists_compatible_coveredLeviBlockPowerTensor` gives a compatible character
`ω`, and `exists_isGenuineMetaplecticTensorProduct` gives a metaplectic tensor product
`τ` relative to `m` at `ω`. Its normalized induction is the product.
