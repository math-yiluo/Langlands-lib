# Rows of the projected transfer on the height domains

Module: `Langlands.Stabilization.Ordinary.HeightRows`.

## Purpose

`Langlands.Stabilization.Ordinary.ProjectedTransfer.Compatible` asks two things of a
set `s` of strongly regular product rows, a source map `r` and a target map `v`: the
source rows in `s` vanish on the kernel of `r`, and the simultaneous vanishing of the
target rows in `s` kills `v`. This module supplies the actual objects for the ordinary
stabilization with transfer after restriction to the height domain and projection to
the central character (Arthur, *A stable trace formula I*, §1 for the domains
`G_V^Z`, §4 for the transfer `f ↦ f'` and the projection (1.1)):

* the realizations of the source and target tests as functions on the height domains;
* the classical, normalized and stable orbital integrals of such functions, with the
  local quotient measures of the transfer data;
* the rows whose target tuple lies in the height domain of the auxiliary group;
* statements computing the rows on the realizations, the height compatibility of
  corresponding points, and the detection of the stably null subspace;
* proofs that these statements give both conditions of `Compatible` and the vanishing
  for irrelevant pairs.

The statements are `Prop`-valued definitions. The module proves the deductions from
them; it does not prove the statements themselves.

## Notation

Throughout, `F` is a number field, `S : Setting F` the ordinary setting with K-group
`S.G`, `d : S.Datum` an endoscopic datum with realization `R`, `Z` a central torus of
`S.G` with character `ζ`, `T : TransferSetup R ζ` the auxiliary data (the auxiliary
group `G̃' = T.aux.H`, the torus `Z̃' = T.central.torus`, the target character),
`D : TransferData T` the local orbital inputs, transfer factors and rational
transversals, and `V` a finite set of places containing every infinite place
(`harch`).

## Realizations

* `sourceBlock`, `sourceRealize`: a source test at the block `i` of `V` (the joint
  infinite block or a finite place) evaluates on the corresponding coordinates of a
  point of the height domain `Z.Domain V`; `sourceRealize` is the tensor-product lift
  of these blocks through `domainProduct`, so that on a pure tensor it is the product
  of the blocks (`sourceRealize_tprod`).
* `targetBlock`, `targetRealize`, `targetRealize_tprod` perform the corresponding
  evaluation on `T.central.torus.Domain V` after including the designated
  summand by `RealizedTests.TargetLevels.block`. The realization is exactly
  `RealizedTests.TargetLevels.geometric`. `OnTarget` requires vanishing off
  `T.aux.H.indices V T.aux.index`, and `targetRealize_onTarget` proves it by
  `geometric_eq_zero`.

A map into a space of geometric tests is tied to these realizations by the equation
`(src f).val = sourceRealize T V harch f` (resp. `targetRealize`).

## Orbital integrals on the height domain

* `extendDomain` extends a function on the height domain by zero to all tuples of
  local points.
* `SourceTuple`, `SourceCosets`, `sourceConj`: a tuple of strongly regular local points
  with component labels, the product of the local centralizer quotients, and the
  conjugate tuple `g⁻¹ x g`.
* `sourceClassical`: the integral of the extended function over the conjugates, for
  the product (`Measure.pi`) of the local quotient measures `m.quotient` of the source
  inputs; `sourceWeight` is the product of the local half-discriminants and
  `sourceOrbital = sourceWeight * sourceClassical`.
* `TargetTuple`, `TargetCosets`, `targetConj`, `targetWeight`, `targetClassical`: the same
  for the auxiliary group. `targetReps` is the product of the local rational
  transversals of the stable inputs in the stable class of a tuple, and
  `targetStable` is the stable orbital integral: the weight of the given tuple times
  the sum of the classical integrals over these transversals.

## Rows

* `rowAt`, `rowTarget`: the local row at a place of `V` (the joint infinite block
  supplies the infinite places) and the target tuple of a row.
* `relevant D V`: the rows whose target tuple lies in the height domain of the
  auxiliary group.
* `sources`, `factor`: the product of the chosen rational source transversals of a row
  and the product of the local transfer factors.

## Hypotheses on the data

* `TorusCoherent m`: points with the same centralizer have the same quotient measure
  (the identity on cosets is measure preserving). Natural measures, the quotient of a
  fixed Haar measure by a Haar measure on the centralizing torus, satisfy it.
* `SigmaFiniteQuotients m`: every local quotient measure is σ-finite; it is used to
  integrate products over the places of `V`.
* `StableNormalization T V b N`: for each strongly regular stable class `δ` of the
  auxiliary group, the sum over its orbits of the normalized lifts of the regular
  normalization `N` agrees on tests satisfying `OnTarget` with a nonzero multiple
  of `targetStable` at a lift on the designated tuple. This includes existence
  of such a lift for every class. It compares the sum for the orbital lifts in
  `N.null` with the sum for the chosen local quotient measures, transversals
  and discriminant on the connected target. Its
  scalar can depend on the class. The condition `RegularModTorus` in
  `RegularStableClass.regular` excludes any nonidentity geometric central translate
  conjugate to the point.
* `ImageCompatible T` requires, for each global component `i`, a homomorphism
  `p : X_F(G_i) → X_F(G')` of rational character groups satisfying `IsCharacterMap`.
  The restrictions of `χ` and `p χ` to `Z` agree via `Z.embed i` and
  `T.central.embed`. At **every** place, for each local image `x` of `y` in the
  localization of `i`, the value of `χ` at `x` equals that of `p χ` pulled back by
  `G̃' → G'` at `y`. The equation uses `characterUnits` in the completion via
  `ComponentLocalization.toPlacePoints`, before norms or logarithms. This records
  the part of compatibility of the admissible torus identifications with global
  characters needed here. Compatibility with central translation alone gives no
  such comparison. For example, with trivial `Z` on the split one-dimensional
  torus, matching by inversion at infinity and by identity at a finite place
  would force the same character pullback to have exponents `−1` and `1`.
* `EllipticImageCompatible T` requires such a `p` with injective real dual map
  `a_{G'} → a_{G_i}` for each `i`. It also requires surjectivity of
  `a_{Z̃'} → a_Z` and containment of the kernel of `a_{G̃'} → a_{G'}` in the
  image of `a_{C̃'}`. These are explicit rank and exactness hypotheses for the
  elliptic comparison, using the auxiliary and central projections and the
  embedding of the auxiliary kernel.
* `TorusDensity T v` requires each strongly regular local auxiliary point `s`
  to lie in the closure of the strongly `G`-regular points with the same
  centralizer (`regularOnTorus`) and the same local height for global characters.
  The topology is the subspace topology on strongly regular points. This is a
  condition on local points alone. It does not mention stable orbital integrals
  or test functions. It is needed even with ellipticity when the local dual
  identifications are independent. For instance, at a real place where a
  quadratic norm-one torus splits, take its product with `Gm` and interchange
  the two split coordinates in the local correspondence to `SL₂ × Gm`.
  If `b` denotes the `Gm` coordinate, strong `G`-regularity now requires
  `b ≠ ±1`. The global characters see `b`, so fixing the identity height forces
  `|b| = 1`. This violates `TorusDensity`.

The character and density conditions are explicit hypotheses. In particular
`IsElliptic` alone does not supply the local compatibilities. The lemma
`torusDensity_of_correction` gives a sufficient criterion for the density
condition. Assume density on the torus before fixing height, and at each `s`
a correction `c` continuous at `s`, fixing `s`, which locally takes strong
`G`-regular points of the torus to strong `G`-regular points at the height of `s`
by central multiplication. For any neighbourhood of `s`, intersect its preimage
under `c` with the neighbourhood where the correction works. Ordinary density
gives a point there, and the central factor preserves its full centralizer.
This expresses the role of split central directions at infinity, where a height
correction must preserve the ambient regularity conditions.

## Statements

* `HeightImageStatement`: under `ImageCompatible T`, if a tuple `y` of points of the
  auxiliary group lies in its height domain and `x` is a tuple of source points with
  `x_v` an image of `y_v` at every place of `V`, then `x` lies in the height domain
  `Z.domain`. Applying logarithmic absolute values and summing the local equations
  gives the height comparison on the global component used by `domain`. The
  pullback square `T.central.preimage` and restriction to `Z` then send a witness
  in `a_{Z̃'}` to one in `a_Z`.
* `HeightPreimageStatement` gives the converse for an elliptic datum under
  `EllipticImageCompatible`. Lift the central height witness along `a_{Z̃'} → a_Z`.
  By injectivity the difference upstairs projects to zero in `a_{G'}`, so it
  comes from `a_{C̃'}`. Its image is central via `T.central.inject_embed`.
* `SourceRowStatement`: under `ImageCompatible T` and σ-finiteness, for a relevant row
  `j` and every source test `f`,
  `sourceRow D V j f = ∑ x ∈ sources D V j, factor D V j x * sourceOrbital T V D.ordinary x (sourceRealize T V harch f)`.
  This uses the representative formula on Arthur p. 64 in the given local
  coordinates. The height statement places the rational representatives in the
  height domain. The factors are the products of the supplied local values on
  both sides. Conversion to the modified factors of (4.9) on p. 65 involves the
  projected basis and the ratios of (1.4) and (1.6), outside this identity.
* `TargetRowStatement`: under σ-finiteness, for a relevant row `j` and every target
  test `g`, `targetRow D V j g = targetStable T V D.stable (rowTarget D V j) (targetRealize T V harch g)`.
* `StableDetectionStatement`: for an elliptic datum with `TorusDensity` at every
  place in `V`, torus-coherent and σ-finite stable
  measures and a regular normalization `N` satisfying `StableNormalization`, a test `φ`
  of the auxiliary group with `φ.val = targetRealize T V harch g` lies in
  `B.stablyNull` as soon as `targetStable` of the realization of `g` vanishes at the
  target tuple of every relevant row. The rows only contain strongly `G`-regular points;
  the passage to all strongly regular points of the height domain calls for
  approximation in the product of the local height fibres and continuity of the
  stable sums along tori with fixed quotient measures. `TorusCoherent` fixes the
  measure along a torus. The statement includes the passage from this local
  geometric input to stable nullity.

## Proved consequences

* `sourceRow_eq_zero`: from `SourceRowStatement`, a source test whose realization
  vanishes is annihilated by every relevant row.
* `mem_stablyNull`: from `TargetRowStatement` and `StableDetectionStatement` with
  the indicated local density, measure and normalization hypotheses, a target
  test annihilated by every relevant `targetRow` has its realized test in
  `B.stablyNull`.
* `compatible_of_le`: for maps `src`, `tgt` into spaces of geometric tests that agree
  with the realizations, and any linear map `e` whose kernel contains `B.stablyNull`,
  `Compatible (relevant D V) src (e.comp tgt)`.
* `compatible`: the case `e = B.stablyNull.mkQ`, evaluation in the stable quotient, as
  required by `Langlands.Stabilization.Geometric.RealizedTransfer.compatible`.
* `domain_normal`: the height domain `Z.domain V j` is a normal subgroup, since the
  height is a homomorphism to a commutative group.
* `sourceConj_eq`, `sourceOrbital_eq_zero`: the conjugates of a tuple are of the form
  `g⁻¹ x g`, so the source orbital integral of a function on the height domain vanishes
  at a tuple outside the height domain.
* `sourceOrbital_irrelevant`: from `HeightPreimageStatement`, for an elliptic datum the
  realized source orbital integrals of the chosen source tuples of an irrelevant row
  vanish.

## Sources

* J. Arthur, *A stable trace formula I. General expansions*, J. Inst. Math. Jussieu 1
  (2002): §1, p. 13 (the sets `Γ^H` of points with height in the image of `a_H`, here
  the height domains); §4, pp. 58–66 (auxiliary data `G̃'`, `Z̃'`, transfer factors
  (4.4), the representative formula on p. 64 and its distinction from (4.9)).
* R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann.
  278 (1987), §1.3 (images and admissible embeddings).
