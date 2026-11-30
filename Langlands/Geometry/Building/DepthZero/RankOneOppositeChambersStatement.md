# Two chambers at a vertex in relative rank one: positive subgroups

Module `Langlands.Geometry.Building.DepthZero.RankOneOppositeChambersStatement`, namespace
`Langlands.Geometry.Building`.

This module states one proposition, `RankOneOppositeChambersPositiveStatement`, and does not
prove it.

## The statement

`RankOneOppositeChambersPositiveStatement.{u}` quantifies over

- a nonarchimedean local field `F` (`Field`, `ValuativeRel`, `TopologicalSpace`,
  `IsNonarchimedeanLocalField`) in universe `u`;
- an affine group scheme `G` over `F` (`IsAffineHom G.X.hom`) and a KP building datum
  `D : KPBuildingDatum G` with the premise `D.SatisfiesGroupAxioms`;
- the premise `Module.finrank ℤ (characterLattice D.base.S) = 1`: the maximal split torus of
  the datum has rank one;
- building facets `x`, `C`, `C'` of `D.base.toValuationBuildingData` and a point `y` of the
  reduced building, with `D.base.IsVertex y`, `y ∈ x.val`, `D.base.IsChamber C.val`,
  `D.base.IsChamber C'.val`, `C ≠ C'`, `y ∈ D.base.buildingFacetClosure C` and
  `y ∈ D.base.buildingFacetClosure C'`.

Its conclusion is the inclusion of subgroups of `G(F)`

```text
(D.quotients.quotient C).positivePoints ⊓ (D.quotients.quotient C').positivePoints
  ≤ (D.quotients.quotient x).positivePoints.
```

For a building facet `Fa`, `(D.quotients.quotient Fa).positivePoints` is the subgroup
`G(F)^{0+}_{Fa}` of Kaletha–Prasad: the image in `G(F)` of the integral sections of the
neutral model at `Fa` whose reduction lies in the residue-field points of the supplied
unipotent radical (`SpecialFibreQuotientData.positivePoints`). It is contained in the parahoric
`D.parahoric Fa`, and when the supplied projection is an fppf quotient by the radical (the
second clause of `SpecialFibreQuotientData.IsReductiveQuotient`, which the group axioms provide),
`SpecialFibreQuotientData.ker_parahoricReduction` (module
`Langlands.BruhatTits.IntegralModels.DepthZeroReduction`) identifies its trace on the parahoric,
`D.parahoricRadical Fa`, with the kernel of the reduction `D.parahoricReduction Fa` from
`D.parahoric Fa` to `D.reductiveQuotientPoints Fa`.

So the statement says that the positive subgroups of two distinct chambers through a vertex
meet inside the positive subgroup of the vertex. Axiom 4.1.22(7) of Kaletha–Prasad gives the
reverse inclusion `G(F)^{0+}_x ⊆ G(F)^{0+}_C` for every chamber `C` incident to `x`, so under
the hypotheses the three groups satisfy `P_{C,0+} ∩ P_{C',0+} = P_{x,0+}`.

## Origin

The statement is not printed in Kaletha–Prasad; it is derived from the axioms on the reductive
quotients and from the structure of reductive groups of semisimple rank one over a field.

Write `Ḡ_x` for the reductive quotient at `x` over the residue field `𝓀 = 𝓀[F]`, and
`℘_x(C) ⊆ Ḡ_x` for the image of the neutral model at `C` (Kaletha–Prasad, Axiom 4.1.22(2)).
In the Library, `℘_x(C)` is `(D.models.facetModels.morphism x C h).reductiveImage
(D.quotients.quotient x)` for the incidence `h : FacetPrecedes _ x C`, and the parts of
Axiom 4.1.22 used below are fields of `FacetAxiomClauses`, reached from `D.SatisfiesGroupAxioms`
as `hD.reductiveQuotients.facets`: `reductive_quotients` (`Ḡ_x` is the maximal reductive
quotient), `parabolic_images` (part (2)), `parabolic_order` (part (5)) and `positive_radicals`
(part (7)). Since `y ∈ x.val` and `y ∈ D.base.buildingFacetClosure C`, the facet `x` is a face
of `C` (`FacetPrecedes _ x C`, by `mem_buildingFacetClosure_iff_facetPrecedes` in module
`Langlands.Geometry.Building.BuildingFacetClosure` and the facet partition), and likewise of `C'`.

1. *Parabolic images.* By Axiom 4.1.22(2) and (5), `C ↦ ℘_x(C)` is a bijection from the facets
   having `x` as a face onto the parabolic `𝓀`-subgroups of `Ḡ_x`, reversing inclusion. Two
   distinct chambers, the maximal such facets, give two distinct minimal parabolic
   `𝓀`-subgroups, which are proper since `x` is not a chamber (Remark 4.1.23). As `𝓀` is
   finite they are Borel subgroups; in the Library this is the second clause of
   `FacetReductiveComparisons`.
2. *Positive subgroups as preimages.* `P_{C,0+}` is the preimage under `P_x → Ḡ_x(𝓀)` of
   the `𝓀`-points of the unipotent radical `R_u(℘_x(C))`. In the Library this is the third
   clause of `FacetReductiveComparisons` (module
   `Langlands.BruhatTits.MaximalProP.FacetReductiveComparisonStatement`), proved under
   `D.SatisfiesGroupAxioms` as `facetReductiveImage_radicalPreimage` (module
   `Langlands.BruhatTits.MaximalProP.FacetRadicalPreimage`) from Axiom 4.1.22(4) and (7) and
   Remark 4.1.23. Hence `P_{C,0+} ∩ P_{C',0+}` is the preimage of
   `R_u(℘_x(C))(𝓀) ∩ R_u(℘_x(C'))(𝓀)`, and since `P_{x,0+}` is the kernel of `P_x → Ḡ_x(𝓀)`,
   the statement is equivalent to the triviality of this intersection.
3. *Rank one.* The codimension of `x` is the `𝓀`-rank of the derived group of `Ḡ_x`
   (Remark 4.1.23). When the relative root system `Φ` of `S` is not empty, the premise
   `finrank = 1` makes the apartment a line, so a vertex has codimension one and `Ḡ_x` has
   semisimple `𝓀`-rank one. Let `P = ℘_x(C)` and `P' = ℘_x(C')`, two distinct minimal
   parabolic `𝓀`-subgroups of the connected reductive `𝓀`-group `Ḡ_x`. In Borel–Tits:
   - by Corollary 4.18, `P ∩ P'` contains the centralizer of a maximal `𝓀`-split torus `T` of
     `Ḡ_x`;
   - by Corollary 4.16 ((i) ⇒ (iv)) `T` lies in the radicals of `P` and of `P'`, so by
     Theorem 4.15(b) there are orderings of the relative roots `Φ(T, Ḡ_x)` with
     `P = Ḡ_{Φ^+}` and `P' = Ḡ_{Φ'^+}`;
   - `Φ(T, Ḡ_x)` is a nonempty root system of rank one, contained in `{±a, ±2a}` for a root
     `a`, so an ordering is determined by the sign of `a`; as `P ≠ P'`, `Φ'^+ = Φ^- = −Φ^+`,
     and by Theorem 4.15(a) `P` and `P'` are opposite;
   - opposite parabolic subgroups satisfy `P ∩ R_u(P') = P' ∩ R_u(P) = {e}` (Proposition 4.10,
     (a) ⇒ (e)).

   So `R_u(P)(𝓀) ∩ R_u(P')(𝓀) ⊆ (P ∩ R_u(P'))(𝓀)` is trivial, which is the claim of step 2.

In the building, step 3 is the fact that the residue of a vertex in a building of rank one is a
set of chambers any two of which are opposite. Equivalently, `C` and `C'` lie in a common
apartment, a line through `x`, on the two sides of `x`, and by Axiom 4.1.22(3) `℘_x(C)` and
`℘_x(C')` are the parabolic subgroups attached to the two opposite orderings of `Φ_x`.

## Degenerate cases

The statement needs no hypothesis beyond those listed.

- *Central split torus.* If `Φ` is empty (the rank-one split torus `S` is central in `G`), the
  common kernel of the relative roots is all of `V(S)`, so the apartment, an affine space under
  the quotient of `V(S)` by that kernel, is a single point. Its only facet is that point, which
  is both a chamber and a vertex of the apartment. Every building facet is then a translate of
  this point, and a facet `Fd` with `FacetPrecedes _ Fd C` equals `C`, so
  `D.base.buildingFacetClosure C = C.val`. Hence `C.val = {y} = C'.val` and `C = C'`: the
  premise `C ≠ C'` fails and the statement holds vacuously.
- *A vertex that is a chamber.* This happens only in the previous case: when `Φ` is not empty
  the apartment is a line, its chambers are open intervals and its vertices are points.
- *Characteristic and tameness.* Steps 1–3 hold over every residue field, including
  characteristic `2`; no tameness hypothesis is involved.

## Sources

- Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
  `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
  `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Axiom 4.1.22, in
  particular parts (2), (3), (4), (5) and (7), and Remark 4.1.23 (printed pp. 163–165, PDF
  pp. 194–196).
- Armand Borel and Jacques Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965),
  `borel-tits-1965-groupes-reductifs`, SHA-256
  `ec6674ba292deaadd77a449f4bad3750db79c0b87b117a892ef6b09bb16357ad` (PDF page = printed
  page − 53): §4.8, opposite parabolic subgroups, and Proposition 4.10,
  the characterization (e) `P ∩ R_u(P') = P' ∩ R_u(P) = {e}` (printed pp. 88–89); Theorem 4.15
  and Corollaries 4.16 and 4.18 (printed pp. 90–92).
