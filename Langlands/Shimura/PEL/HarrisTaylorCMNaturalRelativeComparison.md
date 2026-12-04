# Hecke-linear maps from transporter-natural comparisons of relative cohomology

This module proves the formal part of the Hecke equivariance of a comparison
between relative Lie algebra cohomology and the cohomology of a tower of
levels. It shows that a family of comparison maps, one at each small level,
that is natural for every transporter between levels gives a Hecke-linear
injection. The module constructs no comparison map itself.

## Translation of fixed vectors

Let `σG` be a representation of a group `G` on a complex vector space `W`,
commuting with a representation `σK` of a group `K` and an action `σL` of a
Lie algebra `L` (hypotheses `hK`, `hL`). For subgroups `U`, `U'` of `G` and
`g ∈ G` with `g⁻¹ U' g ⊆ U`, the operator `σG g` sends `U`-fixed vectors to
`U'`-fixed vectors (`translate_mem_fixedVectors`). The restriction is an
intertwiner of the induced `(L, K)`-actions on the fixed vectors
(`fixedLevelTranslate`, `fixedLevelTranslate_apply_coe`). Tensoring with a
coefficient module `E` and passing to relative cohomology in degree `q` for a
Harish-Chandra pair `P` gives the linear map

  `fixedLevelTranslateCohomology g : H^q(P; W^U ⊗ E) → H^q(P; W^{U'} ⊗ E)`.

The map depends only on `g`, not on the proof of the inclusion
(`fixedLevelTranslate_congr`, `fixedLevelTranslateCohomology_congr`).

The Hecke algebra of `U` acts on `W^U` by
`t · v = ∑_{c ∈ supp t} t(c) σG(out c) v`, where `out c` is the chosen
representative of the coset `c ∈ G ⧸ U` (`heckeAct_apply`). It acts on
`H^q(P; W^U ⊗ E)` through the module structure
`fixedLevelTensorCohomologyModule`. Let `U' ⊆ U` satisfy
`(out c)⁻¹ U' (out c) ⊆ U` for every `c` in the support of `t`. Then
translation by `1`, applied after `t`, is the sum of the translations by the
representatives:

- on fixed vectors, as intertwiners (`fixedLevelTranslate_hecke`);
- on relative cohomology (`fixedLevelTranslateCohomology_hecke`). The proof
  uses the linearity of `cohomologyMapLinear` in the intertwiner and the
  compatibility of `cohomologyMap` with composition.

## Small levels

Let `σ` be an involution on a finite-dimensional rational algebra and let
`G_f = σ.FiniteAdelicPoints`. Small levels are levels of the opposite group,
and the ordinary level of a small level `U` is its inverse-opposite subgroup
`ordinary(U)` of `G_f`. The ordinary element of a transporter `b : V ⟶ U` is
`(unop b.element)⁻¹`, as in `towerLeg_apply_transporter`. This element `a`
satisfies `a⁻¹ ordinary(V) a ⊆ ordinary(U)` (`element_conj_mem`).

- `ordinary_mono`: inclusion of small levels gives inclusion of their
  ordinary levels.
- `transporterOfLe g h`: the transporter from a small level `V` contained in
  the conjugate level `restrictedConj (op g⁻¹) U` to `U`. It is an inclusion
  followed by the conjugation arrow, and its ordinary element is `g`
  (`element_transporterOfLe`).
- `exists_conj_refinement`: for every finite set `S ⊆ G_f`, the level `U` has
  a small refinement contained in `restrictedConj (op g⁻¹) U` for every
  `g ∈ S`. It is a finite intersection of small levels.

## Natural comparisons and Hecke linearity

Let `F` be a level-trivial presheaf of complex `Γ`-representations on small
levels. Let `π` be the representation of `G_f` on its tower (the colimit over
small levels, `towerAction`). A `NaturalRelativeComparison` consists of:

- linear maps `map U : H^q(P; W^{ordinary(U)} ⊗ E) → F(U)` for every small
  level `U`;
- naturality: for every transporter `b : V ⟶ U`, the pullback of `F` along
  `b` after `map U` equals `map V` after translation by the ordinary element
  of `b`;
- injectivity of every `map U`.

Proved for such a comparison `c`:

- `ι_map_eq_translate`: for `V ⊆ U`, the image of a class at level `U` in the
  tower equals the image of its translate by `1` at level `V`. This is
  naturality along the inclusion transporter, whose ordinary element is `1`.
- `representation_ι_map`: for `V` contained in the conjugate level of `U` by
  `g`, `π g` sends the image of a class at level `U` to the image of its
  translate by `g` at level `V`. This combines naturality along
  `transporterOfLe g h` with `towerLeg_apply_transporter`.
- `ι_map_hecke`: in the tower, the image of `t · x` is
  `∑_{c ∈ supp t} t(c) π(out c)` applied to the image of `x`. The proof
  passes to a common refinement given by `exists_conj_refinement` and
  combines the two previous lemmas with
  `fixedLevelTranslateCohomology_hecke`.
- `exists_heckeLinear_injective`: under `TowerFixedVectorComparison F`,
  composing `map U` with the identification `towerFixedLegEquiv` of `F(U)`
  with the `ordinary(U)`-fixed vectors of the tower gives an injective map
  that is linear over `LevelHeckeAlgebra ℂ ordinary(U)`. Linearity is
  `ι_map_hecke` together with `heckeAct_apply` for the tower representation.

## Mathematical origin

The Hecke operator of a double coset acts on the cohomology of a tower of
levels as a sum over coset representatives of right translations. A
comparison with relative Lie algebra cohomology that commutes with all right
translations between levels is therefore Hecke-equivariant. Matsushima's
formula relies on this for the Hecke action on cohomology (Borel–Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of Reductive
Groups*, VII.5; Harris–Taylor, *The Geometry and Cohomology of Some Simple
Shimura Varieties*, III.2). This module states the formal reduction for the
small-level towers of the Library.
