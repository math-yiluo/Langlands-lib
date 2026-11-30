# Naturality of the identity piece of the geometric lemma

Module
`Langlands.Representation.Geometric.SelfIntersectionPieceNaturality`, namespace
`Langlands.Aubert.General.RepresentedParabolic`.

## Provenance

This module is internal. It adds naturality statements to two published linear equivalences:

- `fullLeviJacquetEquiv` (module `Langlands.Representation.Geometric.DegenerateJacquetPieces`):
  the Jacquet module along a parabolic whose Levi map is an isomorphism is the representation
  itself.
- `GeometricLemmaIntersectionDatum.selfPieceEquiv` (module
  `Langlands.Representation.Geometric.SelfIntersectionPiece`): suppose the intersection datum
  `D` at a double coset `P z P` of one represented parabolic has `P' = M ∩ zPz⁻¹` equal to all
  of `M`. Then the graded piece `D.pieceFunctor.obj X` of the geometric lemma (Renard VI.5.1)
  is linearly equivalent to `X`. The piece is the induction along `Q' = M` of the Jacquet
  module of `X` along `P' = M`, transported by the isomorphism `D.e`. The equivalence first
  evaluates an induced function at `1` (`isoParabolicInductionEquiv`, whose value on `f` is
  `f(1)` by `isoParabolicInductionEquiv_apply`), which gives an element of that Jacquet
  module, and then applies `fullLeviJacquetEquiv`.

Renard, *Représentations des groupes réductifs p-adiques* (2026), VI.5.3, Proposition (iii)
(printed p.173 / PDF p.179), writes the corresponding successive quotients as conjugates
`wρ`. The module `MaximalLeviBlockFullness`, part of the proof of VII.1.3, Corollary (iii)
(printed pp.226–227 / PDF pp.232–233), uses `selfPieceEquiv` at the identity double coset for
all objects `X` of a block together with the maps between them. It therefore needs the
naturality in `X`, which is proved here. Both results are proved, and the only axioms are
`propext`, `Classical.choice` and `Quot.sound`.

## Results

- `fullLeviJacquetEquiv_naturality p l r hp hr hl hmul g w` (with `[IsIso l]`): for
  `g : π ⟶ π'` of smooth representations of `G(F)` and `w` in the Jacquet module of `π`,
  `fullLeviJacquetEquiv π' (r_P g w) = g (fullLeviJacquetEquiv π w)`. Proof: `w` is a class
  `mk x` (`Jacquet.Localization.mk_surjective`), and on classes both sides are `g x`
  definitionally.
- `GeometricLemmaIntersectionDatum.selfPieceEquiv_naturality D g y` (with `[IsIso D.p']`): for
  `g : X ⟶ Y` of smooth representations of `M(F)` and `y` in `D.pieceFunctor.obj X`,
  `D.selfPieceEquiv Y ((D.pieceFunctor.map g) y) = g (D.selfPieceEquiv X y)`. Proof: the
  isomorphism instances `D.isIso_l'_of_isIso_p'`, `D.isIso_q'_of_isIso_p'` and
  `D.isIso_lQ'_of_isIso_p'` are installed. The evaluation-at-`1` factor commutes with the
  induced maps definitionally, so the claim reduces to `fullLeviJacquetEquiv_naturality`
  for the Levi datum `D.p', D.l', D.r'`.
