# The residual split rank comparison from a smooth integral model

The module `Langlands.Endoscopy.Weighted.FacetGeometricResidualModel` reduces
`GeometricResidualSplitRankStatement` of `FacetGeometricSplitRank` to the
existence of a suitable smooth integral model of the chart group,
`GeometricResidualModelStatement`. It states this existence and does not prove
it. It proves that the existence gives `GeometricResidualSplitRankStatement`
(`geometricResidualSplitRank_of_model`).

## The model statement

`GeometricResidualModelStatement` has exactly the binders and hypotheses of
`GeometricResidualSplitRankStatement`: a based datum `D`, sets of indices `W`
and `R`, a finite field `k : Type r`, a nonarchimedean local field `F : Type u`
with field frame `A : FieldFrame k F`, tame frame and tame grading, a chart
`C : Chart R P`, words `w : Words W`, a transport `t : Transport R k` and a
toral point `v`, with `WaldspurgerGood N (ringChar k)`,
`Module.finrank ℤ D.X ≤ N`, `C.NormalizedBy w`, `C.Realizes t`,
`t.Position v`, and root values `v (D.datum.root a)` whose denominators are
prime to the residue characteristic. For every standard geometric grading
`Γ : GeometricGrading t v w` and every grading `L : M.Grading` of a residual
group with `L.Descends Γ` it asserts that there is
`𝒢 : LocalFieldIntegralModel F C.G` with `𝒢.IsSmooth` and

`splitRank (identityComponent L.C) ≤ splitRank 𝒢.specialFibre`.

Here `𝒢` is an affine flat finite-type group scheme over the valuation ring
`𝒪[F]` with an identification of its generic fibre with `C.G`
(`Langlands.GroupScheme.IntegralModel.LocalField`). The left side is a split
rank over `k`, the right side a split rank over the residue field `𝓀[F]` of
`F`. The field frame identifies the two fields (`FieldFrame.residue`), but they
live in the universes `r` and `u`, so the statement compares the two split ranks
as elements of `ℕ∞` and does not compare the group schemes.

### Mathematical origin

The proposition is a derived intermediate statement; its use is the
implication `geometricResidualSplitRank_of_model` proved below. It isolates the
Bruhat–Tits part of the residual comparison, whose expected proof is outlined in
`FacetGeometricSplitRank.md` under "Mathematical origin". This module does not
prove it.

The expected model is the parahoric group scheme of `C.G` at the point of the
reduced building of `C.G` over `F` determined by `v`: a smooth affine group
scheme over `𝒪[F]` with generic fibre `C.G` (Bruhat and Tits, *Groupes
réductifs sur un corps local II*, Publ. Math. IHÉS 60 (1984): §4.6 over the
maximal unramified extension, where the group is quasi-split, and étale descent
to `𝒪[F]` in §5.1, 5.1.8).
The geometric input described in `FacetGeometricSplitRank.md` identifies the
identity component of `L.C` with the maximal reductive quotient over `k` of the
connected special fibre of this group scheme, transported along
`FieldFrame.residue`. The residue field is finite, hence perfect, so the
unipotent radical of the connected special fibre is split and the quotient map
preserves split rank; `LocalFieldIntegralModel.splitRank_quotient_le` of
`Langlands.GroupScheme.IntegralModel.LocalFieldSplitRank` records the resulting
bound when the quotient is given as an fppf quotient by a smooth connected
unipotent closed subgroup. The connected special fibre is a closed subgroup of
the special fibre, so its split rank is at most that of the special fibre.

Every smooth model satisfies `splitRank 𝒢.specialFibre ≤ splitRank C.G`
(`LocalFieldIntegralModel.splitRank_specialFibre_le`). So the model statement
implies the residual comparison, and the reduction below uses no other input.
For the parahoric model at a point of the apartment of a maximal split torus of
`C.G`, Corollaire 5.1.11 of Bruhat and Tits (loc. cit., p. 150) makes the
canonical image of that torus a maximal split torus of the connected special
fibre, so this inequality is an equality there.

## Proof of the reduction

`geometricResidualSplitRank_of_model` proves
`GeometricResidualSplitRankStatement` from `GeometricResidualModelStatement` at
the same universe levels. Under the hypotheses of the residual comparison, the
model statement provides a smooth model `𝒢` of `C.G` with
`splitRank (identityComponent L.C) ≤ splitRank 𝒢.specialFibre`, and
`LocalFieldIntegralModel.splitRank_specialFibre_le 𝒢` bounds the right side by
`splitRank C.G`. The proof of that bound lifts split tori of the special fibre
over the Henselian ring `𝒪[F]` (`splitRank_residue_le`) and transports the
generic fibre along `𝒢.genericIso`.
