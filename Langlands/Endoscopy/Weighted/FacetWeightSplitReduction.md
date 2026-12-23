# Reduction of the relative splitting to root, chamber and face data

The module `Langlands.Endoscopy.Weighted.FacetWeightSplitReduction` reduces
`Facet.FaceSplittingStatement` (module `FacetWeightSplit`) to four
statements. The first is `SplittingAtZeroStatement` of `HeightSplitting`:
the Euclidean splitting formula for twisted weights at the origin, as in
Arthur, *The trace formula in invariant form* (Ann. of Math. 114, 1981),
§6, Lemma 6.3. The other three concern inherited data and are stated
here:

- `RootSetStatement`,
- `FaceChamberStatement`,
- `FaceParabolicStatement`.

The theorem `faceSplitting_of_pieces` proves that these statements imply
`FaceSplittingStatement`. It uses the chamber and face statements at the
universes of both fields. This is the passage, in Waldspurger, *Endoscopie
et changement de caractéristique : intégrales orbitales pondérées* (Ann.
Inst. Fourier 59, 2009), §4.7, from Arthur's splitting formula for
(G, M)-families to formula (5) for the weights. The module does not prove
the four statements.

## The three statements

All three have the hypotheses of `FaceSplittingStatement` for one field:
the good-characteristic and rank bounds `WaldspurgerGood N (ringChar k)`
and `finrank ℤ D.X ≤ N`, invariance `t.Invariant e` of the metric, the
position `t.Position v₀` of the base point, and inherited data
`Y : Inherited t S W v₀ e P`.

**`RootSetStatement`.** The vectors `t.rootVectors e R` form an
`IsRootSet`. These are the nonzero restrictions of the absolute roots of
`G` to the fixed apartment `t.flat e ∅`. This is the fact of
Borel–Tits theory that the restrictions of the absolute roots to a maximal
split torus form the relative root system.

**`FaceChamberStatement`.** There is a bijection `c` from the index set
`Fin (Y.parabolics.n + 1)` of the rational parabolics with Levi `M` onto
the chambers `GMFamily.parabolics` of `t.rootVectors e R` on the central
flat `t.inside e S`. For every `g` the family
`-Y.chamberHeights c g` is an `IsPositiveOrthogonalSet`, and every
rational parabolic `J : Y.Parabolic T q` has `J.FaceData c`.

- `Inherited.coord` sends a height in `rationalCharacters Y.M.G →+ ℝ`
  to its point in `t.inside e S`, through the inverse of the evaluation
  isomorphism `Y.M.eval t e` of `Y.height`.
- `Inherited.chamberHeights c g` attaches to the chamber `c b` the
  coordinates of the height `H_{P_b}(g)` of the chart `b`. It is `0` on
  sets that are not chambers.
- `Inherited.Parabolic.FaceData c J` has four fields:
  - `face`: the root vectors of `q \ T` form a face of the root vectors
    of `G` on `t.inside e S`;
  - `levi`: the Levi roots `leviRoots` of that face are the root vectors
    of `T`;
  - `chamber`: a chart `b` lies in `J.Q` exactly when the chamber `c b`
    contains the face;
  - `height`: for such a chart, `J.heightVector g` minus the height of
    the chart is orthogonal to the flat `t.flat e T`.

This is Arthur's dictionary between the parabolics in `P(M)` and the
chambers of `a_M`, in §1 of the 1981 paper, together with the positive
`A_M`-orthogonal set `{-H_P(g)}` of §6 (pp. 36–41). The valuation
heights of the Library are `-ord`, which is Arthur's `H_M` divided by
`log q`. With that sign, the negatives of the heights form the positive
orthogonal set, and the chamber of `P` is the cone of its positive roots.

**`FaceParabolicStatement`.** Let `J : Y.Parabolic T q`, and let `h` be
a point of `t.inside e S` at which some root vector of `T` is positive.
Then there is a rational parabolic
`Y.Parabolic (faceLevi t e T h) (faceRoots t e T q h)`. Here:

- `faceLevi t e T h` is the set of roots of `T` whose root vector
  vanishes at `h`;
- `faceRoots t e T q h` is `q \ T` together with the roots of `T` whose
  root vector is nonnegative at `h`.

It is the standard parabolic `Q' ⊆ Q` of the face of `h` in the
relative root system of the Levi `L` of `Q`.

## Auxiliary results

- **Euclidean lemmas**, in the namespace `GMFamily`:
  - `isLeviSpace_centralSpace`: the common kernel of a subset of the roots
    is a Levi space;
  - `IsPositiveOrthogonalSet.isOrthogonalHeights`: a positive orthogonal
    set of negatives is an orthogonal set of heights;
  - `isOrthogonalHeights_sub`: differences of orthogonal sets are
    orthogonal sets;
  - `leviRoots_union`: the Levi roots of a union of faces;
  - `exists_parabolics_superset`: every face lies in a chamber.
- **Root vectors**, in the namespace `Transport`:
  - monotonicity, unions and selections of `rootVectors`;
  - `isLeviSpace_inside`: the central flat of `S` is a Levi space of the
    root vectors of any `T ⊇ S`;
  - `relativeIso`: the isometry of `t.relative e S T` with the
    orthogonal complement of `t.inside e T` in `t.inside e S`.
- **Faces of a point**:
  - `rootVectors_faceRoots_diff`: the root vectors of
    `faceRoots \ faceLevi` are those of `q \ T` together with
    `posSet (t.rootVectors e T) h`;
  - `InnerFace.ofPoint`: the inner face of `h`;
  - `faceIndex`, `facePoint` and `innerFaces`: the nonempty faces of the
    root vectors of `T` on `t.inside e S`, a point for each, and their
    inner faces;
  - `enumerates_innerFaces`: these inner faces satisfy `Enumerates`.

  They depend only on `t`, `e`, `S`, `T` and `q`, so both fields use the
  same list of inner faces.
- **Inherited data**:
  - `Inherited.Parabolic.levi_subset_roots`: `T ⊆ q` for every rational
    parabolic. It follows from the Lie algebra of the Levi chart, the
    restriction of the chart and the inclusion `J.Q.inclusion`;
  - `Inherited.Parabolic.faceChambers`: the structure
    `Parabolic.FaceChambers` of `FacetFaceChambers` for the face of `J`,
    built from its face data. Its isometry is `relativeIso`, after
    `faceSpace_eq_inside` identifies the face space with `t.inside e T`;
  - `Inherited.Parabolic.faceWeight_eq_twistedWeight_of_faceData`: the
    face weight of `J` is the twisted weight `twistedWeight` of the Levi
    roots of its face, evaluated at the chamber heights. It is proved by
    `FaceChambers.faceWeight_eq_twistedWeight` of `FacetFaceChambers`
    with the proved hull statement `weightHull`.

## Proof of the reduction

Fix one field and `J : Y.Parabolic T q`, and take `c` from
`FaceChamberStatement`. The root vectors of `T` form a root set by
`isRootSet_leviRoots`, applied to the face of `J`. Restricting the
positive orthogonal set to the chambers over the face gives a positive
orthogonal set for the root vectors of `T`, by
`isPositiveOrthogonalSet_face`. By
`faceWeight_eq_twistedWeight_of_faceData`, both sides of the identity
become twisted weights of these root vectors at the restricted chamber
heights.

`twistedWeight_add_of_splitting` of `HeightSplitting` takes the splitting
at zero as input. It writes the twisted weight at `g x` as a sum over the
faces of the root vectors of `T`. Each term is the twisted weight of the
Levi roots of the face at `g`, times `splittingFunction` at the face
height `faceHeight` of the difference of the two families. The empty face
gives the term `v_M^Q(g)`, by `leviRoots_empty` and
`splittingFunction_empty`. `Finset.sum_congr` and the enumeration
`facePoint` reindex the remaining faces by `innerFaces`.

`Parabolic.face_term` treats one face. Choose the parabolic `L` for the
face from `FaceParabolicStatement`, and its face data from
`FaceChamberStatement`.

- The twisted weight of the face is `L.faceWeight g`, by
  `faceWeight_eq_twistedWeight_of_faceData` for `L`,
  `rootVectors_faceRoots_diff` and `leviRoots_union`.
- The face height is the height of a chamber containing the face. Its
  difference from the height of `L`, at `g x` minus at `g`, is orthogonal
  to the flat of `faceLevi t e T h`, by the `height` field of the face
  data of `L`. The face space of the face lies in that flat by
  `faceSpace_posSet_le`. So `splittingFunction_eq_of_sub_mem_orthogonal`
  of `FaceHeightDifference` replaces the face height by
  `t.intoInside e L.contains (L.heightVector (g * x) - L.heightVector g)`.

This gives `Inherited.Parabolic.splits_of_pieces`, the identity
`J.Splits` for the list `innerFaces`. `faceSplitting_of_pieces` applies it
in both fields with the same enumeration, using `RootSetStatement` and
both dictionaries.
