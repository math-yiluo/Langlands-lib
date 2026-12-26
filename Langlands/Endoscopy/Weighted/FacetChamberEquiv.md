# The chamber dictionary of the rational parabolics with a given Levi

The module `Langlands.Endoscopy.Weighted.FacetChamberEquiv` completes the bijection between the
rational parabolics with Levi component `M` of inherited data `Y : Inherited t S W v₀ e P` and
the chambers of the root vectors of `G` on the central flat `t.inside e S` of `S`. It also proves
the first half of the positivity of the chamber heights: the heights of two adjacent chambers
differ by a multiple of the normal of their common wall. This is part of Arthur's dictionary
between the parabolics `P ∈ 𝓟(M)` and the chambers of `𝔞_M` (Arthur, *The trace formula in
invariant form*, Ann. of Math. 114 (1981), §§1–2), and of the positivity of the family of
negative heights `{−H_P(g)}`, `P ∈ 𝓟(M)`, as an orthogonal set (Arthur, *The characters of
discrete series as orbital integrals*, Invent. Math. 32 (1976), Lemma 3.6, p. 221, where (3.5)
concerns the difference `−H_P(x) − (−H_{P′}(x))` for adjacent `P`, `P′`). The sign matters:
negating the family reverses the sign of the coefficient in the positivity condition (loc. cit.,
p. 217), so the positive orthogonal set is the family of negative heights, not `{H_P(g)}`.

The chamber map `Inherited.chamberMap`, its injectivity and the face data of every rational
parabolic for a dictionary agreeing with the chamber map come from the modules
`FacetChamberDictionary` and `FacetChamberHeights`.

## Regular points and surjectivity

- `Inherited.inner_eq_zero_iff_of_isRegular`: at a regular point `p` of the central flat (in the
  sense of `GMFamily.IsRegular`), a root `a ∈ R` has `⟪t.rootVector e a, p⟫ = 0` exactly when
  `a ∈ S`. One direction is the definition of the central flat. For the other, the integral
  pairing of the first chart `Y.parabolics.chart 0` gives a point of the central flat at which
  exactly the roots of `S` vanish (`Restricts.pairing_root_eq_zero_iff`); a root vanishing at the
  regular point `p` has zero restriction to the central flat by regularity, so it vanishes at
  that point as well.
- `Inherited.chamberMap_surjective`: every chamber `posSet (t.rootVectors e R) p`, `p` regular,
  is the chamber of some rational parabolic with Levi `M`. The integral direction
  `t.integralDirection e p` (module `FacetRationalDirection`) has the signs of `p` on the roots
  and is invariant under the transport. By `Chart.Realizes.exists_inApartment` (module
  `FacetApartmentDescent`) it is the pairing of a rational cocharacter `ψ` in the apartment of
  `Y.C`. Its zeros on `R` are the roots of `S`, so its centralizer is that of the cocharacter of
  the first chart, which is represented by `Y.i`. The parabolic `P(ψ)` with this Levi
  (`fixedLeviParabolicModel`) is one of the listed parabolics `Y.parabolics.chart b`
  (`LocalParabolics.complete`). Two cocharacters in the apartment with the same parabolic have
  the same signs on the roots (`InApartment.parabolic_eq_iff`), so the chamber of
  `Y.parabolics.chart b` is the set of root vectors positive at `p`
  (`Transport.posSet_flatDirection_subset_iff`).
- `Inherited.chamberEquiv`: the bijection `Fin (Y.parabolics.n + 1) ≃ GMFamily.parabolics
  (t.rootVectors e R) (t.inside e S)` given by the chamber map, with `chamberEquiv_apply`.
- `Inherited.faceData_chamberEquiv`: for `he : t.Invariant e`, every rational parabolic
  `J : Y.Parabolic T q` has the face data `J.FaceData Y.chamberEquiv`
  (`Inherited.Parabolic.faceData` of `FacetChamberHeights`).

## The heights of adjacent chambers

Both results below take as a hypothesis the statement `FaceParabolicStatement` of
`FacetWeightSplitReduction` (rational parabolics of the faces), together with the hypotheses of
the chamber dictionary: `WaldspurgerGood N (ringChar k)`, `Module.finrank ℤ D.X ≤ N`,
`t.Invariant e` and `t.Position v₀`.

- `Inherited.exists_parabolic_of_point`: for every point `z` of the central flat there are root
  sets `T`, `q` and a rational parabolic `J : Y.Parabolic T q` such that every root of `T`
  vanishes at `z` and every root vector of `q \ T` is positive at `z`. If no root vector is
  positive at `z`, then every root vanishes at `z` (roots come in opposite pairs,
  `Chart.neg_mem_roots`) and `J` is the whole group `Y.top` of `FacetInheritedTop`, built from
  `chartHeightStatement` (module `FacetChartHeightProof`). Otherwise `FaceParabolicStatement`
  applied to `Y.top` and `z` gives `J` with Levi roots `faceLevi t e R z` and roots
  `faceRoots t e R R z`, and `rootVectors_faceRoots_diff` identifies its root vectors outside
  the Levi with the root vectors positive at `z`.
- `Inherited.neg_chamberHeights_sub_mem_span`: let `p`, `p'` be chambers adjacent along `v`
  (`GMFamily.IsAdjacentAlong`). For every `g`, the difference
  `(-Y.chamberHeights Y.chamberEquiv g) p - (-Y.chamberHeights Y.chamberEquiv g) p'` lies in
  the line `Submodule.span ℝ {v}`.

  Proof. `ChamberWall.nonempty` (module `LocalChamberWall`) gives a point `z` of the common
  wall: the root vectors positive at `z` lie in both chambers, and a root vector vanishes at `z`
  exactly when its restriction to the central flat is a multiple of `v`. Take `J` from
  `exists_parabolic_of_point` at `z`. By the chamber field of its face data, both parabolics
  `b`, `b'` of `p`, `p'` lie in `J.Q`, and by the height field the height vector of `J` differs
  from the coordinates of both chamber heights by vectors orthogonal to `t.flat e T`. Hence the
  difference of the two chamber heights is orthogonal to `t.flat e T`. A vector `x` of the
  central flat orthogonal to `v` lies in `t.flat e T`: every root of `T` vanishes at `z`, so its
  restriction is a multiple of `v`, and it vanishes at `x`. So the difference is orthogonal to
  `v`ᗮ, that is, it lies on the line through `v`.

The sign of the coefficient, which together with this result makes the negative chamber heights
a positive orthogonal set (`IsPositiveOrthogonalSet`), is not proved in this file.
