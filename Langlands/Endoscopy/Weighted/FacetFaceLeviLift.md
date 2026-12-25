# Chambers of a parabolic of `G` and of the Levi of a face

This module compares the rational parabolics of `G` lying in a rational parabolic `Q = J.Q.P`
with Levi `L = J.L.G` against the rational parabolics of `L`. All of them have the same Levi
`M = Y.M.G`. The comparison is the one used in Waldspurger 2009, §5.3, proof of Lemme 5.1
(pp. 1787–1790): the parabolics `P ⊆ Q` of `G` with Levi `M` correspond to the parabolics
`P ∩ L` of `L` with Levi `M`, and the height of `P` at a point of `L(F)` is the height of
`P ∩ L` taken with respect to `K ∩ L(F)`. The module proves parts 1 and 3 of
`Langlands.Endoscopy.Weighted.Facet.FaceLeviStatement`; the module
`Langlands.Endoscopy.Weighted.FacetFaceLeviProof` ([FacetFaceLeviProof](FacetFaceLeviProof.md))
proves part 2 and the whole statement.

## Group-scheme input

- `exists_parabolic_inf_levi`. Let `G` be connected reductive, `p : P ⟶ G` a parabolic with
  rational Levi `l : M ⟶ P`, and `q : Q ⟶ G` a parabolic with rational Levi `n : N ⟶ Q`. Assume
  `N` lies in `M` through `j : N ⟶ M` (`j ≫ l ≫ p = n ≫ q`) and contains a maximal split torus
  `i` of `G`. Then there is a parabolic `p' : P' ⟶ M` with rational Levi `l' : N ⟶ P'`,
  `l' ≫ p' = j`, whose image in `G` is `M ∩ Q`. The proof applies
  `Langlands.GroupScheme.representedParabolicLeviIntersection` (Borel–Tits) to `P`, `Q` and the
  torus. The Levi `M'` it returns has image `M ∩ N = N` in `G`, so
  `IsClosedSubgroup.sourceIsoOfRangeEq` identifies `M'` with `N`.
  `IsRationalLeviSubgroup.iso_comp` transports the Levi property along that isomorphism, and the
  equation `l' ≫ p' = j` holds because `l ≫ p` is a monomorphism.
- `exists_parabolic_inf_levi_radical`. In the same situation, let `rQ : U ⟶ Q` be a geometric
  unipotent radical of `Q` with `N × U ≅ Q` by multiplication. Then the parabolic `p' : P' ⟶ M`
  can be chosen together with a geometric unipotent radical `r' : W ⟶ P'` whose image in `G` is
  `M ∩ U` (`range (r' ≫ p' ≫ l ≫ p) = range (l ≫ p) ⊓ range (rQ ≫ q)`), and every point `y` of
  `P'` is a product `l'(m) · r'(u)` of a point of `N` and a point of `W`. The proof is the one of
  `exists_parabolic_inf_levi`, keeping the radical and the multiplication isomorphism that
  `representedParabolicLeviIntersection` also returns; the decomposition of `y` is the inverse of
  that isomorphism followed by the identification of its Levi factor with `N`.

## Heights

`LocalParabolic.height` is the valuation height of the Levi component of an Iwasawa factor
`g = p(b) k`, where `k` is integral.

- `LocalParabolic.retract_comp_character_of_hom`: the Levi retractions of a chart `C` of `L` and
  of a chart `D` of `G` agree on rational characters of `M` along any homomorphism `φ` of their
  parabolics with `C.l ≫ φ = D.l`. The proof is the one of
  `LocalParabolic.retract_comp_character`, through `hom_eq_to_splitTorus_of_levi`. That lemma
  needs both charts in the same group; this one does not.
- `LocalParabolic.height_eq_of_range_le`: let `j : L ⟶ G` be a monomorphism with `i₁ ≫ j = i`
  that maps the parabolic of `C` into that of `D` and the integral points of `L` into those of
  `G`. Then `C.height g = D.height (j g)`. An Iwasawa factor `g = C.p(b) k` maps to the Iwasawa
  factor `j g = D.p(φ b) j(k)`, where `φ` is the factorization of `C.p ≫ j` through `D.p`, and
  the previous lemma compares the two Levi components.
- `LocalParabolic.height_map_mul`: `C.height (C.p y * g) = valuationHeight M (C.retract y) +
  C.height g`. Translating an Iwasawa factor by `y` gives another Iwasawa factor.

## Chambers

Let `J : Y.Parabolic T q` and let `L : J.Slice s v d`. The slice carries the complete list
`L.parabolics` of rational parabolics of `J.L.G` with Levi `J.j`, and its heights are taken with
respect to `J.model`. `J.compact` says that the integral points of `J.model` are those of the
model of `G` that lie in `J.L.G`.

- `Inherited.Parabolic.exists_slice_chamber`. For a chamber `a : J.Chambers` (a parabolic `E` of
  `G` with Levi `M` inside `Q`), a maximal split torus of `G` inside `M` exists by
  `ParabolicLeviTorus.exists_maximalSplitTorus_factor` (with
  `Langlands.GroupScheme.parabolicDynamic`). `exists_parabolic_inf_levi` then gives `E ∩ L` as a
  parabolic of `L` with Levi `M`. Completeness of `L.parabolics` gives a chart `b` with that
  image, so the parabolic of `b` maps into `E`, and `height_eq_of_range_le` gives equal heights.
- `Inherited.Parabolic.exists_chamber_of_slice`. A chart `C` of the slice lifts, by
  `Langlands.Aubert.General.RepresentedParabolic.leviParabolicExtension` (Borel–Tits 1965,
  Proposition 4.4(c)), to a parabolic `R ⊆ Q` of `G` with Levi `M` and `R ∩ L = C`.
  Completeness of `Y.parabolics` gives a chamber with that image, and `height_eq_of_range_le`
  gives equal heights.
- `Inherited.Parabolic.range_faceVertices_eq`: at `g ∈ L(F)` the projected vertices
  `J.faceVertices (J.l g)` and `L.parabolics.vertex (Y.M.project t e Y.height T) g` have the
  same set of values. This follows from the two previous results.

## Parts 1 and 3 of the statement

- `Inherited.Parabolic.faceWeight_map_levi` is part 1:
  `J.faceWeight (J.l g) = arthurWeight volume (L.parabolics.vertex (Y.M.project t e Y.height T) g)`.
  `faceWeight_eq_hull` writes the face weight as the Arthur weight of `J.faceVertices`.
  `arthurWeight` is the volume of the convex hull of the set of values, and the previous result
  says the two sets of values are equal. The Borel structures on the relative flat are the ones
  of `Langlands.Endoscopy.Weighted.Facet.FaceLeviStatement`.
- `Inherited.Parabolic.leviLifts` is part 3: a rational Levi `i₁ : L₁ ⟶ H` of a rational
  parabolic `q₁ : H ⟶ J.L.G` is a rational Levi of a rational parabolic `R` of `G`, with
  `i ≫ q = i₁ ≫ q₁ ≫ J.l`. `R` is the parabolic `H U_Q` given by `leviParabolicExtension`.
