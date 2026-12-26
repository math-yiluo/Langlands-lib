# Positivity of the negative chamber heights

The module `Langlands.Endoscopy.Weighted.FacetChamberPositivity` proves that, for inherited data
`Y : Inherited t S W v₀ e P` and a rational point `g` of `G`, the negative chamber heights
`-Y.chamberHeights Y.chamberEquiv g` form a positive orthogonal set
(`GMFamily.IsPositiveOrthogonalSet`) on the central flat `t.inside e S`, provided the forms of the
radical determinants decrease across each wall. This is the positivity of the family
`{-H_P(g)}`, `P ∈ 𝓟(M)`, as an `(G, M)`-orthogonal set (Arthur, *The characters of discrete series
as orbital integrals*, Invent. Math. 32 (1976), Lemma 3.6; Arthur, *The trace formula in invariant
form*, Ann. of Math. 114 (1981), §§1–2).

## The wall comparison

`Inherited.FormLtAcrossWalls Y : Prop` is the statement that for chamber parabolics `a`, `b`
whose chambers `Y.chamberMap a` and `Y.chamberMap b` are adjacent along `v`
(`GMFamily.IsAdjacentAlong (t.rootVectors e R) (t.inside e S)`), and for radical models
`Z : Y.RadicalModel a`, `Z' : Y.RadicalModel b` (module `FacetRadicalSign`),
`Z'.form v < Z.form v`. Here `RadicalModel.form` is the linear form on the central flat given by
the height pairing with the determinant of the adjoint action on the unipotent radical. In
Arthur's argument, crossing the wall exchanges between the two radicals exactly the roots that
are proportional to the wall normal, so the two forms differ at `v` by the pairings of those
roots with `v`. This file states `FormLtAcrossWalls` and does not prove it.

## Positivity

`Inherited.isPositiveOrthogonalSet_of_form_lt Y h3 hN hX he hv₀ hlt g` has the hypotheses

- `h3 : FaceParabolicStatement` (module `FacetWeightSplitReduction`): every point of the central
  flat has a rational parabolic adapted to it;
- `hN : WaldspurgerGood N (ringChar k)`, `hX : Module.finrank ℤ D.X ≤ N`, `he : t.Invariant e`,
  `hv₀ : t.Position v₀`, the standing hypotheses of `FaceChamberStatement`;
- `hlt : Y.FormLtAcrossWalls`, the wall comparison above.

Its conclusion is
`IsPositiveOrthogonalSet (t.rootVectors e R) (t.inside e S) (-Y.chamberHeights Y.chamberEquiv g)`:
for chambers `p`, `p'` adjacent along `v`, the difference of the two values is `s • v` with
`0 ≤ s`.

## Proof

Let `p` and `p'` be adjacent along `v`, and let `b` and `b'` be the indices with
`Y.chamberEquiv b = p` and `Y.chamberEquiv b' = p'`; by the definition of
`Inherited.chamberHeights` the two values are `-Y.coord ((Y.parabolics.chart b).height g)` and
`-Y.coord ((Y.parabolics.chart b').height g)`.

1. *The line.* `Inherited.neg_chamberHeights_sub_mem_span` (module `FacetChamberEquiv`, from
   `h3`) gives `s` with `(-h g) p - (-h g) p' = s • v`, that is
   `Y.coord (H_b g) - Y.coord (H_{b'} g) = -(s • v)` with `H_b g = (Y.parabolics.chart b).height g`.
2. *The two signs.* Choose radical models `Z : Y.RadicalModel b` and `Z' : Y.RadicalModel b'`
   (`Inherited.nonempty_radicalModel`, module `FacetRadicalSign`).
   `RadicalModel.form_height_sub_nonpos` (the Iwasawa sign of the radical determinant, module
   `FacetRadicalSign`) gives `Z.form (Y.coord (H_b g) - Y.coord (H_{b'} g)) ≤ 0` and
   `Z'.form (Y.coord (H_{b'} g) - Y.coord (H_b g)) ≤ 0`. By linearity these read
   `0 ≤ s * Z.form v` and `s * Z'.form v ≤ 0`.
3. *The wall.* `hlt` for `p = Y.chamberMap b` and `p' = Y.chamberMap b'` gives
   `Z'.form v < Z.form v`. Subtracting, `0 ≤ s * (Z.form v - Z'.form v)` with a positive second
   factor, so `0 ≤ s` (`nonneg_of_mul_nonneg_left`).
