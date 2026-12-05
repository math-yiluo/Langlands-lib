# Fibre values and exponential coordinates at complex points

This module links the algebraic fibres of a line bundle at the complex points of a
scheme with the analytic coordinates of an `ExponentialCoordinate`. It is used in
`ComplexAppellHumbertWeil` to turn comparisons of algebraic fibres into ratios of
complex numbers.

## Charts and fibre values

- `pullbackUnitIso_hom_app_sectionPullback` and its restricted form
  `pullbackUnitIso_hom_app_sectionPullbackLE` show that the canonical comparison
  `f^* 𝒪_Y ≅ 𝒪_X` sends the pullback of a function `a` to `f^♯ a`. Both follow from
  the description of the unit of the pullback adjunction
  (`pullbackUnitAdjunction`).
- A `ModuleChart M` is an open `U` with a frame `M|_U ≅ 𝒪_U` and a section
  `gen` of `M` over `U` that the frame sends to `1`. `exists_moduleChart` gives a
  chart of a line bundle around every point. It takes a local trivialization from
  the definition of a line bundle and lifts the preimage of `1` along the bijection
  between sections of `M` and of its restriction (`sectionPullback_bijective_of_isOpenImmersion`).
  `ModuleChart.exists_eq_smul_gen` writes every section over a smaller open as a
  function times the restricted generator, and identifies the function with the
  frame value of the section.
- For a point `q : Spec ℂ ⟶ X` and a frame `Φ : q^* M ≅ 𝒪_{Spec ℂ}` of the fibre,
  `fibreValue q Φ s ∈ ℂ` is the value in `Φ` of a section `s` of `M` over an open
  containing `q`, and `0` otherwise. `top_le_preimage_of_mem` records that an open
  containing the image of `q` pulls back to all of `Spec ℂ`. The fibre value is
  unchanged under restriction of `s` (`fibreValue_restrict`). Composing `Φ` with an
  automorphism `θ` of `𝒪_{Spec ℂ}` multiplies it by the complex scalar of `θ`
  (`fibreValue_trans`, using `structureAutScalar`). In the frame obtained by
  evaluating a chart frame at a lift of `q` (`evaluateFrame`), the fibre value is
  the value at the point of the chart function of `s` (`fibreValue_evaluateFrame`).

## Coordinates

Let `u : ComplexExponential A` be an exponential of an abelian scheme over
`Spec ℂ` and `c : ExponentialCoordinate u L` coordinates of a line bundle `L`.

- `complexLocalValue_eq_appLE` computes `complexLocalValue` at a complex point as
  the image of the function under the ring map of the point.
- `coord_eq_fibreValue_mul_coord_gen`: if `exp w` lies in a chart `C`, then for a
  section `s` defined at `exp w`,
  `c.coord V s w = fibreValue (exp w) Φ_C s · c.coord C.U C.gen w`, where `Φ_C` is
  the fibre frame evaluated from the chart. The proof writes the restriction of
  `s` to `V ∩ C.U` as `a · gen` and uses the restriction and multiplication laws
  of `c`.
- `appellHumbertFactor_ne_zero`: under `c.IsAppellHumbert F α`, the factor
  `e_l(z)` never vanishes, because `|α(l)| = 1`.
- `exists_coordSection`: at every complex point `P` some section `s` over an open
  `V ∋ P` has nonzero coordinate at every `w` with `exp w = P`. The nondegeneracy
  of `c` gives this at one preimage, and the transformation law with the nonzero
  factor transfers it to the others. `coordOpen` and `coordSection` are chosen
  witnesses.
- `frameCoord u hc w q Φ` is the coordinate at `w` of the vector of a frame `Φ`
  of the fibre of `L` at `q`: the coordinate of `coordSection` divided by its
  fibre value in `Φ`. It is meaningful when `q = exp w`. In analytic terms it is the
  ratio of the vector `Φ⁻¹(1)` of the fibre `L_{exp w}` to the trivializing
  section of `exp^* L^an` at `w`. Its laws:
  - `frameCoord_add_period`: `frameCoord (w + l) = e_l(w) · frameCoord w` for a
    period `l`, from the transformation law of `IsAppellHumbert`;
  - `frameCoord_trans`: composing `Φ` with an automorphism `θ` divides it by the
    scalar of `θ`;
  - `frameCoord_evaluateFrame`: in a chart frame it is the coordinate of the chart
    generator, which is nonzero;
  - `frameCoord_ne_zero`: it never vanishes when `q = exp w`.
- `nonempty_fibreFrame`: the fibre of a line bundle at every complex point has a
  frame, obtained by evaluating a chart.

## Sources

The coordinates are those of the statement module `ComplexAppellHumbertStatement`,
which models the analytic line bundle of `L` on D. Mumford, *Abelian Varieties*
(Oxford University Press, 1970), §2, printed p. 20 (literature ID
`mumford-abelian-varieties-full-scan`). The lemmas here are elementary consequences
of the definitions and are not taken from a source.
