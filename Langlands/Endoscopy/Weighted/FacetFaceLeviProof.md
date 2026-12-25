# Face weights and heights restricted to the Levi of a face: the proof

`Langlands.Endoscopy.Weighted.Facet.faceLeviStatement` proves
[`Langlands.Endoscopy.Weighted.Facet.FaceLeviStatement`](FacetFaceLevi.md) for all universes
`i x y r u w`. Parts 1 and 3 are `Inherited.Parabolic.faceWeight_map_levi` and
`Inherited.Parabolic.leviLifts` of the module
`Langlands.Endoscopy.Weighted.FacetFaceLeviLift` ([FacetFaceLeviLift](FacetFaceLeviLift.md)).
This module proves part 2, `Inherited.Parabolic.exists_levi_parabolic`, and assembles the three
parts.

Source: Waldspurger, *Endoscopie et changement de caractéristique : intégrales orbitales
pondérées*, Ann. Inst. Fourier 59 (2009), §5.3, proof of Lemme 5.1 (pp. 1787–1790). For a face
`Σ_{Q'}` with Levi `L' ⊆ L`, the proof works with the parabolic `Q' ∩ L` of `L`, with unipotent
radical `U_{Q'} ∩ L`, and uses `v^{Q'}_M(l) = v^{Q' ∩ L}_M(l)`, `H_{Q'}(l) = H_{Q' ∩ L}(l)` for
`l ∈ L(F)` and `H_{Q'}(pg) = H_{Q' ∩ L}(p) + H_{Q'}(g)` for `p ∈ (Q' ∩ L)(F)`. The Lean proof
follows the argument given in [FacetFaceLevi](FacetFaceLevi.md), "Why it holds".

## Comparing the two transports

`L.restriction : t.Restricts s _` says that the transport `s` of the slice is the restriction of
the transport `t` of the ambient datum to the roots `T`. Three lemmas in the namespace
`Facet.Transport.Restricts` say that the objects built from `t` and from `s` have the same
underlying vectors in `V`. Each proof destructs the two transports, substitutes the equal
weights and closes by `rfl`.

- `coe_ofBijective_symm`: the central vector with given values on the rational characters of a
  chart is the same for `t` and `s`.
- `coe_project`: the projection of a valuation height onto a relative flat is the same.
- `arthurWeight_eq`: two finite families in the relative flats of `t` and of `s` with the same
  set of values in `V` have the same `arthurWeight`, because the Arthur weight depends only on
  the set of values (`arthurWeight` unfolds to the volume of a convex hull of that set).

## Group-theoretic lemmas

- `LocalParabolic.height_one`: the height of the identity is zero.
- `SubgroupFunctor.range_le_of_comp_mono`: an inclusion of ranges after composition with a
  monomorphism `j` gives the inclusion before it.
- `Inherited.Parabolic.exists_levi_factor`: for a parabolic `K : Y.Parabolic T' q'` with
  `T' ⊆ T`, the Levi `K.L.G` of `K` factors through the Levi `J.L.G` of `J`,
  `κ ≫ J.l = K.l`. `Chart.Restricts.exists_direction` writes `J.L.G` as the centralizer of a
  cocharacter `ψ` whose pairing with a root of `R` vanishes exactly on the roots of `T`
  (`Chart.Restricts.pairing_eq_zero_iff`). Since the roots of `K.L` lie in `T`,
  `Chart.Restricts.le_centralizer` puts `K.L.G` inside that centralizer, and
  `SubgroupFunctor.exists_factor_of_range_le` gives the factorization.
- `Inherited.Parabolic.heightVector_map_mul`: `K.heightVector (K.Q.p y * g) =
  K.heightVector (K.Q.p y) + K.heightVector g`, from `LocalParabolic.height_map_mul` and
  `height_one`.
- `Inherited.Parabolic.lie_inf`: let `p' : P' ⟶ J.L.G` be a parabolic whose image in `G` is
  `L ∩ Q'` (`range (p' ≫ J.l) = range J.l ⊓ range K.Q.p`). A point `J.L.expand (X, z)` of the
  Lie algebra of `J.L.G` lies in the Lie algebra of `P'` if and only if `z a = 0` for every root
  `a ∈ T` outside `q' ∩ T`. The Lie algebra of `P'` is mapped injectively into that of `G` by
  `J.l` (`Lie.targetMapLinear_injective`). For a subgroup functor `U` represented by
  `j`, a Lie vector of `G` lies in the image of the Lie algebra of the source of `j` if and only
  if, as a point over the dual numbers, it lies in `U` (`mem_range_of_represented_iff`). By the hypothesis on `p'`, the condition becomes
  membership in the Lie algebras of `J.L.G` and of `K.Q.P`. The first always holds and the
  second is the field `K.lie`, read through `J.restricts.expand` and `insertRoots`.

## Chambers inside `Q'` and inside `Q' ∩ L`

Fix `K`, the factorization `κ`, the parabolic `p' : P' ⟶ J.L.G` with image `L ∩ Q'`, its
rational Levi `l' : K.L.G ⟶ P'` with `l' ≫ p' = κ`, and its unipotent radical `r'` with image
contained in `U_{Q'}`, every point of `P'` being a product `l'(m) r'(u)`.

- `Inherited.Parabolic.exists_levi_chamber`: for a chamber `a : K.Chambers` (a parabolic `E` of
  `G` with Levi `M` inside `Q'`) and `g ∈ L(F)`, there is a chart `b` of the slice inside `P'`
  with `(L.parabolics.chart b).height g = (Y.parabolics.chart a).height (J.l g)`. It is the chart
  given by `Inherited.Parabolic.exists_slice_chamber`, whose parabolic maps into `E ⊆ Q'` and
  into `L`, hence into `L ∩ Q'`.
- `Inherited.Parabolic.exists_chamber_of_levi`: conversely, for a chart `C` of the slice inside
  `P'` and `g ∈ L(F)`, there is a chamber `a : K.Chambers` with the same height at `J.l g`. A
  maximal split torus of `L` inside `M` exists by
  `GroupScheme.ParabolicLeviTorus.exists_maximalSplitTorus_factor`, and
  `exists_parabolic_inf_levi` (applied to `P'` and `C`) gives `C ∩ L'` as a parabolic `P''` of
  `L' = K.L.G` with Levi `M`.
  `Langlands.Aubert.General.RepresentedParabolic.leviParabolicExtension` then gives the
  parabolic `R = P'' U_{Q'}` of `G` with Levi `M`, contained in `Q'`, with
  `R ∩ L' = P''`. Completeness of `Y.parabolics` gives a chamber `a` with image `R`. To compare
  heights with `LocalParabolic.height_eq_of_range_le`, the proof shows that `C` maps into `R`.
  A point of `C` is a point `l'(m) r'(u)` of `P'`. The unipotent radical of `P'` lies in the
  parabolic `C ⊆ P'` (`range_normalUnipotent_le_nestedParabolic`), so `l'(m)` lies in `C`.
  Hence `m` lies in `P'' = C ∩ L'`, which lies in `R`. Finally `r'(u)` lies in `U_{Q'}`, and
  `U_{Q'}` lies in the parabolic `R ⊆ Q'` (`range_normalUnipotent_le_nestedParabolic` again).

## Part 2: `Inherited.Parabolic.exists_levi_parabolic`

Let `K : Y.Parabolic T' q'` with `T' ⊆ T`. The proof obtains `κ` from `exists_levi_factor` and
the equation `K.j ≫ κ = J.j` from `J.l` being a monomorphism. It then takes a unipotent radical
`rK` of `K.Q`, and a maximal split torus of `G` inside `M` from a chart of `Y.parabolics` and
`exists_maximalSplitTorus_factor`. `exists_parabolic_inf_levi_radical` of the module
`FacetFaceLeviLift`, applied to `J.Q`, `K.Q` and `κ`, gives
`p' : P' ⟶ J.L.G` with rational Levi `l'`, `l' ≫ p' = κ`, image `L ∩ Q'` in `G`, and a unipotent
radical `r' : W ⟶ P'` with image `L ∩ U_{Q'}`.

The parabolic `J₂ : L.inherited.Parabolic T' (q' ∩ T)` has Levi `K.L` with `j := K.j`,
`l := κ`, and the fields of `K` for `contains`, `retains` and `model`. Its chart `Q₂` is
`⟨P', p', l', …⟩`, whose covering field comes from `LocalParabolics.enlarge` applied to
`L.parabolics`. Its other fields are filled as follows.

- `restricts` is `Chart.Restricts.of_comp J.restricts K.restricts`.
- `lie` is `lie_inf`.
- The unipotent radical is `r'`.
- `compact` follows from `K.compact`, `J.compact` and `κ ≫ J.l = K.l`.
- `height` is the bijectivity of the evaluation of `K.L` for `s`, transported from that of `t`
  by `L.restriction.bijective_eval`.

The three conjuncts:

- **Heights.** `height_eq_of_range_le` with `j := J.l` gives `Q₂.height g = K.Q.height (J.l g)`,
  using `range (p' ≫ J.l) ≤ range K.Q.p` and `J.compact`. Then `coe_ofBijective_symm` gives
  equal vectors in `V`.
- **Face weights.** `faceWeight_eq_hull` writes both face weights as Arthur weights of the
  projected vertices, and `arthurWeight_eq` reduces the claim to the equality of the two sets of
  values in `V`. The inclusion `⊆` is `exists_levi_chamber` and the inclusion `⊇` is
  `exists_chamber_of_levi`; in each case `coe_project` identifies the projected vertices.
- **Translation.** The map `p' ≫ J.l` factors through `K.Q.p` by some `φ`. Then the heights
  conjunct and `heightVector_map_mul` give
  `K.heightVector (J.l (p' b) * g) = J₂.heightVector (p' b) + K.heightVector g` in `V`.

## Assembly

`Facet.faceLeviStatement` introduces the data of the statement and returns
`⟨faceWeight_map_levi, exists_levi_parabolic, leviLifts⟩`.
