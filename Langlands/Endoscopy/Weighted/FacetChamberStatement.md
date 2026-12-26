# The chamber dictionary from the rational parabolics of the faces

The module `Langlands.Endoscopy.Weighted.FacetChamberStatement` proves that the statement
`FaceParabolicStatement` of `FacetWeightSplitReduction` implies the statement
`FaceChamberStatement` of the same module: for inherited data `Y : Inherited t S W v₀ e P` there
is a bijection `c` between the rational parabolics of `Y` with Levi `M` and the chambers of the
root vectors of `G` on the central flat `t.inside e S`, such that the negative chamber heights
`-Y.chamberHeights c g` form a positive orthogonal set for every rational point `g`, and every
rational parabolic `J` of `Y` has the face data `J.FaceData c`. This is Arthur's dictionary
between `𝓟(M)` and the chambers of `𝔞_M` together with the positivity of `{-H_P(g)}` as an
orthogonal set (Arthur, *The trace formula in invariant form*, Ann. of Math. 114 (1981), §§1–2;
*The characters of discrete series as orbital integrals*, Invent. Math. 32 (1976), Lemma 3.6).

The premise `FaceParabolicStatement` concerns a rational parabolic `J : Y.Parabolic T q` of `Y`
and a point `h` of the central flat `t.inside e S` of the fixed Levi `M` (whose roots are `S`,
not the Levi roots `T` of `J`) at which some root vector of `T` is positive
(`posSet (t.rootVectors e T) h ≠ ∅`). It gives a rational parabolic
`Y.Parabolic (faceLevi t e T h) (faceRoots t e T q h)`, whose Levi roots are the roots of `T`
vanishing at `h` and whose roots are those of `q` outside `T` together with those of `T`
nonnegative at `h`. Every root of `T` vanishes on the central flat of `T` itself, so no point of
that flat satisfies the positivity condition.

## Declarations

- `Inherited.formLtAcrossWalls Y : Y.FormLtAcrossWalls`: the radical forms of the chamber
  parabolics decrease across every wall. It is `RadicalModel.form_lt` (module
  `FacetRadicalForm`) applied to the adjacency and the two radical models.
- `FaceChamberOfParabolicStatement : Prop` is `FaceParabolicStatement → FaceChamberStatement`
  (with the same universe parameters), and `faceChamberOfParabolicStatement` proves it.
- `faceChamberStatement_of_faceParabolic h3 : FaceChamberStatement` for
  `h3 : FaceParabolicStatement`.
- `faceSplitting_of_faceParabolic h0 h1 h3 h3' : FaceSplittingStatement` for
  `h0 : SplittingAtZeroStatement`, `h1 : RootSetStatement` and `FaceParabolicStatement` at the
  two field universes `u` and `u'`.

## Proof

Given the standing hypotheses `hN`, `hX`, `he`, `hv₀` of `FaceChamberStatement` and `Y`, the
bijection is `Y.chamberEquiv` (module `FacetChamberEquiv`), the chamber map of the rational
parabolics with Levi `M` made bijective.

- *Positivity.* `Inherited.isPositiveOrthogonalSet_of_form_lt` (module `FacetChamberPositivity`)
  gives the positivity of `-Y.chamberHeights Y.chamberEquiv g` from `h3`, the standing
  hypotheses and `Y.formLtAcrossWalls`.
- *Face data.* `Inherited.faceData_chamberEquiv he J` (module `FacetChamberEquiv`).

`faceSplitting_of_faceParabolic` is `faceSplitting_of_pieces` (module
`FacetWeightSplitReduction`) with both chamber hypotheses supplied by
`faceChamberStatement_of_faceParabolic`. This file does not prove `SplittingAtZeroStatement`,
`RootSetStatement` or `FaceParabolicStatement`.
