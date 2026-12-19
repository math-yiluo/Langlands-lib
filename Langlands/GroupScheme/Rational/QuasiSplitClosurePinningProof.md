# Galois-compatible pinnings of quasi-split groups over an algebraic closure: proof

Module `Langlands.GroupScheme.Rational.QuasiSplitClosurePinningProof`, namespace
`Langlands.GroupScheme`.

`quasiSplitClosurePinning : QuasiSplitClosurePinningStatement.{u}` proves the proposition
`QuasiSplitClosurePinningStatement` of module
`Langlands.GroupScheme.Rational.QuasiSplitClosurePinning`, at every universe `u` and with no
added premise: for a field `k` of characteristic zero, an algebraic closure `K` of `k` and a
quasi-split group scheme `G` over `Spec k` with affine structure morphism,
`GaloisCompatiblePinningData k K G` is nonempty. The only axioms used are `propext`,
`Classical.choice` and `Quot.sound`.

The proof uses neither `CharZero k` nor any property of `K` other than its algebraic
closedness (`IsAlgClosure.isAlgClosed`), which is used once, to embed a finite splitting field
of a torus into `K`.

## Route

The Library's `IsQuasiSplit.exists_galoisCompatiblePinningData` (module
`Langlands.GroupScheme.Rational.QuasiSplitCompatiblePinning`) constructs the same data over a
finite Galois extension. Its construction assumes `FiniteDimensional k K` at a single point:
the choice of simple root vectors fixed by their Galois stabilizers
(`SplitPinning.galoisCompatibleRepinning`, module
`Langlands.GroupScheme.Rational.SteinbergCompatiblePinning`), which uses Hilbert 90 for a
finite group of automorphisms. This module repeats that construction for an arbitrary field
extension `K / k` and a group `G` locally of finite type, obtaining the fixed vectors from
`Lie.exists_ne_zero_baseChangeGaloisEquiv_eq_of_finrank_eq_one` (module
`Langlands.GroupScheme.Lie.BaseChangeFixedBasis`) instead. All other steps use the Library's
declarations, none of which assumes finiteness of `K / k`.

## Declarations

Write `G_K` for the base change of `G` along `algebraBaseMap k K`.

- `SplitPinning.galoisCompatibleRootPinningOfLocallyOfFiniteType`,
  `SplitPinning.galoisCompatibleRepinningOfLocallyOfFiniteType` and
  `SplitPinning.galoisCompatibleRootParametrizationsOfLocallyOfFiniteType`, with the theorems
  `..._galois`, `..._rootVectors` and `..._compatible`. They take a split pinning `p` of
  `G_K`, a torus `T` over `k` with `j : T.toGrp ⟶ G`, an isomorphism of the pinning torus with
  `T_K` under which the pinning inclusion is the base change of `j`, and a group action `ρ` of
  `K ≃ₐ[k] K` on the simple roots transporting the roots by
  `characterLattice.galoisRepresentation k K T`; they assume `LocallyOfFiniteType G.X.hom` and
  nothing about `K / k`. They return root-line trivializations with the torus, root datum and
  base of `p`, whose root vectors satisfy
  `Lie.baseChangeGaloisEquiv k K G σ (rootVector a) = rootVector (ρ σ a)`, and normalized
  simple-root maps compatible with `ρ` (`SplitPinning.RootMapsGaloisCompatible`). These are
  the counterparts of `SplitPinning.galoisCompatibleRootPinning`,
  `SplitPinning.galoisCompatibleRepinning` and `SplitPinning.galoisCompatibleRootParametrizations`,
  which assume `FiniteDimensional k K` instead.
- `GaloisCompatiblePinningData.ofRegularCocharacterOfLocallyOfFiniteType`: the counterpart of
  `GaloisCompatiblePinningData.ofRegularCocharacter` without `FiniteDimensional k K`, for `G`
  locally of finite type. From a torus `T` over `k` with `i : T.toGrp ⟶ G` such that `T_K` is a
  split maximal torus of the connected reductive `G_K`, a reduced root datum of `i_K` and a
  cocharacter of `T` pairing nonzero with every root, it builds the data with the base
  determined by the cocharacter and the descended action
  `IsRootDatumOf.descendedRegularCocharacterSimpleAction`.
- `TorusCentralizerTorusData.nonempty_galoisCompatiblePinningData_of_isSplitTorus`: for a
  connected reductive `G` locally of finite type, the centralizer torus `C` of a split torus
  `A` (a `TorusCentralizerTorusData`) gives nonempty `GaloisCompatiblePinningData k K G` over
  every field extension `K / k` over which `C` splits. It is the counterpart of
  `TorusCentralizerTorusData.nonempty_galoisCompatiblePinningData` without
  `FiniteDimensional k K`, and uses the published `rootDatumExistence` instead of a hypothesis.
- `quasiSplitClosurePinning`: the target theorem.

The module also contains private helpers. Most are copies of the private declarations of
`Langlands.GroupScheme.Rational.SteinbergCompatiblePinning`, which that module does not
export: an equivariant choice of vectors from stabilizer-fixed vectors, the coordinate of a
line through a nonzero vector, the weight space of a pinning read on the descended torus,
Galois transport of simple root lines, and the re-trivialization of the root lines through a
chosen family of vectors. The private `exists_stabilizer_fixed_simpleVector` is the new step,
described next.

## Proof of the fixed simple root vectors

Let `a` be a simple root and `W` its weight space in the Lie algebra of `G_K`; the pinning
trivialization makes `W` a `K`-line. For every `σ` with `ρ σ a = a`, Galois transport of
simple root lines (the private `galois_mem_simpleWeightSpace`, which uses the published
`RelativeRoot.galois_mem_actionWeightSpace` and the root transport hypothesis) shows that
`Lie.baseChangeGaloisEquiv k K G σ` maps `W` into the weight space of `ρ σ a = a`, i.e. into
`W`. `Lie.exists_ne_zero_baseChangeGaloisEquiv_eq_of_finrank_eq_one`, applied to `W` and the
set of these `σ`, gives a nonzero vector of `W` fixed by the whole stabilizer of `a`. As in the
finite case, an equivariant choice over the orbits of `ρ` turns these vectors into a family
`f` with `σ (f a) = f (ρ σ a)`, the root lines are re-trivialized through `f`, and the
compatibility of normalized root maps follows from the published
`SplitPinning.rootMapsGaloisCompatible_of_rootVectors`.

## Proof of `quasiSplitClosurePinning`

Let `k`, `K` and `G` be as in the statement, with `hG : IsQuasiSplit G`.

1. `hG.isConnectedReductive` makes `G` smooth, hence locally of finite type.
2. `IsQuasiSplit.exists_maximalSplitTorus_with_torusCentralizer`, with the published
   `dynamicCentralizerReductive` and `parabolicDynamic`, gives a maximal split torus
   `a : A.toGrp ⟶ G` and a representing closed subgroup `c : C ⟶ G` of its centralizer which is
   a torus; these are packaged as a `TorusCentralizerTorusData a`, exactly as in
   `IsQuasiSplit.exists_galoisCompatiblePinningData`.
3. The published `torusFiniteGaloisSplitting` gives a finite extension `E / k` over which `C`
   splits. `IsAlgClosed.lift` embeds `E` into `K` over `k`; with the resulting algebra
   `E → K` the tower `k → E → K` is a scalar tower, so
   `algebraBaseMap E K ≫ algebraBaseMap k E = algebraBaseMap k K`.
   `IsSplitTorus.baseChange` and the tower isomorphism
   `StarActionFiniteStage.groupTowerIsoOf` then show that `C_K` is split.
4. `TorusCentralizerTorusData.nonempty_galoisCompatiblePinningData_of_isSplitTorus`, applied
   with the splitness of `A` (from `IsMaximalSplitTorus`) and the connected reductivity of `G`,
   gives `Nonempty (GaloisCompatiblePinningData k K G)`.

## Mathematical origin

The statement is the existence of a `k`-splitting `(B, T, {X_α})` of a quasi-split group,
stable under the Galois group, as fixed by R. E. Kottwitz, *Transfer factors for Lie
algebras*, Represent. Theory 3 (1999), §4.3, p. 134. The proof follows the Library's
construction over a finite Galois extension, described above; the step replacing Hilbert 90
is the elementary descent of a Galois-stable line in `K ⊗_k Lie(G)` explained in
[`Lie.BaseChangeFixedBasis`](../Lie/BaseChangeFixedBasis.md).
