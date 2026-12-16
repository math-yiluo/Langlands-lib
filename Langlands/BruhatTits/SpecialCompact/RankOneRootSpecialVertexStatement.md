# A special apartment vertex for a prescribed root element in relative type A₁

The declarations are in `Langlands.BruhatTits.SpecialCompact`.

For `B : ParahoricBuildingData G`, write `Kₓ` for
`B.apartment.specialCompactSubgroup x`. This is the stabilizer in `G(F)¹`
of the image of `x` in the reduced building. Membership requires both
fixation and membership in the common norm kernel of the rational characters.

`IsSpecialVertexForRootElement B a g x` packages three conditions.

* In the affine root system of `B.apartment`, `x` is special and is a vertex.
* `g` lies in `Kₓ`.
* There is an ordered pair `(v,w)` in `Kₓ × Kₓ` satisfying
  `RelativeRoot.IsOppositeFactorPair B.i a g (v,w)`. Thus both factors lie in
  `U₋ₐ(F)` and `v * g * w` normalizes the chosen maximal split torus.

This predicate leaves the hypotheses on `a` and `g` to the caller.
`RankOneRootSpecialVertexStatement.{u}` quantifies over all nonarchimedean
local fields `F : Type u` of either characteristic, affine group schemes `G`
over `F` and data `D : KPBuildingDatum G` satisfying `D.SatisfiesGroupAxioms`.
Set `B := D.base`. The data include `B.isConnectedReductive` and
`B.isMaximalSplitTorus`. For every character `a` of `B.S` with
`relativeRoots B.i = {a, -a}` and every `g ≠ 1` in `Uₐ(F)`, the statement
asserts the existence of `x : B.Apartment` satisfying the predicate above.
The point may depend on `g`. In particular, a valid assignment supplies the
required one-group axioms by `KPBuildingAssignment.IsAvailableFor.groupAxioms`.
No existence of building data is asserted.

## Mathematical origin

This is a derived consequence of the apartment and root-group formalism of
Kaletha and Prasad. Proposition 2.11.17 gives the opposite pair. Axiom 4.1.6
and corrected Remark 4.1.7 associate a common wall to all three elements,
with the negative affine functional for each opposite factor. In type A₁
all wall directions agree. A point of this wall is therefore special by
Definition 1.3.39(1) and a vertex by Proposition 1.3.43(3). The root groups
at the wall fix it, and the norm restriction in the stabilizer of Axiom 4.1.2
is automatic for root elements. The predicate combines the Library's
`IsSpecialApartmentVertex`, `specialCompactSubgroup` and `IsOppositeFactorPair`
to express this conclusion at one point.

* Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
  `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
  `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
  Definition 1.3.39 and Proposition 1.3.43, pp. 29–30 (PDF 60–61),
  Proposition 2.11.17, p. 136 (PDF 167), Axioms 4.1.2, 4.1.6 and 4.1.8 and
  Remark 4.1.7, pp. 158–160 (PDF 189–191).
* Kaletha–Prasad, *Corrections and additions*, 1 November 2024,
  `kaletha-prasad-2024-corrections`, SHA-256
  `23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`,
  PDF p. 27, §4.1. In particular the opposite factors carry index `-a`
  in Remark 4.1.7 and AS 3 includes the identity in both filtration groups.
