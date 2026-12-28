# A framed Picard group from a cameral component

This construction concerns a single geometric fibre of the rigidification
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.5.6 and
Proposition 4.5.7 (pp. 62–63). It uses the comparison with fixed points on
a normalized component from §§4.8–4.9. Representability of the unframed
Picard functor under a finite étale bound on sections remains an explicit
input `UnframedPicardPremise`. The construction gives no relative
representability assertion over the Hitchin base.

Work with a smooth proper geometrically connected curve over a field in
good characteristic, a toral twist with a represented finite étale outer
torsor, a regular cameral evaluation, and a line twist with smooth affine
commutative coefficient group. Over an algebraically closed extension
choose a split component with subgroup pair `L` and a lift over the
regular locus. The mark on the curve can be any regular point.

* `sectionBound_of_component` assumes that the fixed group of the split
  torus for `L.2` is finite and formally unramified. The mark makes the
  regular open nonempty. `fixedComponentComparison` provides a map to
  the fixed group on the curve, invertible on this open, and supplies
  finite étale sections of the target. `sectionBound_of_comparison`
  pulls the bound back to the centralizer. The same comparison gives a
  torus evaluation extending across the cover. The geometric curve is
  integral and the cover is finite flat surjective and étale over the
  regular locus. Thus `TorusEvaluation.field_injective` gives injective
  evaluation at the mark on every test scheme.
* `rigidifiedOfComponent` applies `rigidifiedOfSections` to these two
  facts and the unframed premise. The resulting smooth group represents
  classes of centralizer torsors with a frame at the mark.
* `rigidifiedOfVanishing` replaces the fixed group hypotheses by vanishing
  of invariant cocharacters under `L.2` and invertibility of its order in
  the extension field. The subgroup is finite since the Weyl group and
  the outer group are finite. `coinvariantFiniteness` gives finite
  coinvariants, and `fixedTorusCoinvariants` gives finiteness and formal
  unramifiedness after choosing a basis of the cocharacter lattice.
