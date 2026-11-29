# The descended group of a polarization-preserving datum

Let `P : Prerequisites`, `A` an abelian scheme over `U`, `W : DualWitness A` and
`lam : A ⟶ W.dual P` with `W.IsPolarization P lam`. This module shows that the diagonal
Poincaré bundle `bundle P W lam = (1, λ)^*𝒫` is ample after every base change to an affine
locally noetherian scheme, and uses it to descend the group scheme of a
polarization-preserving Čech datum along a surjective étale map to a locally noetherian
base. It is internal derived content.

## Ampleness

`bundle_baseChange_isAmple` shows, for an affine locally noetherian `V` and `c : V ⟶ U`,
that the pullback of `bundle P W lam` along `pullback.fst A.X.hom c` is ample. With the
published pullback dual witness `W' = W.pullback P c` and pullback map
`lam' = W.pullbackMap P c W' lam`:

- `lam'` is a polarization, by the prerequisite `P.polarizationBaseChange`;
- `bundle P W' lam'` is ample: its restriction to every residue-field fibre is ample by
  the published `DualWitness.diagonalBundle_isAmple_onFibre`, and the published
  `properAffineFibrewiseAmple` (a line bundle on a proper scheme over an affine locally
  noetherian base that is ample on every fibre is ample) applies;
- `DualWitness.parameterMap_pullbackMap` identifies the classifier of `lam'` with the
  canonical base change of the classifier of `lam`, and the published
  `poincareDiagonalBaseChangeIso` identifies `bundle P W' lam'` with the pullback of
  `bundle P W lam`; ampleness passes along this isomorphism (`IsAmple.of_iso`).

This follows the argument of `DualWitness.diagonalBundle_isAmple_onFibre`, with the
residue field replaced by an affine base.

`bundle_isBaseChangeAmple` states that `bundle P W lam` is base-change ample for
`A.X.hom` (`LineBundle.IsBaseChangeAmple`). An arbitrary pullback square over `c` is
compared with the chosen fibre product by its isomorphism `isoPullback`; pullback along
this isomorphism, an affine morphism, preserves ampleness (the published
`IsAmple.pullback_of_isAffineHom`), and `LineBundle.pullbackComp` identifies the
iterated pullback.

## The descended group

`groupSolution D hlam hcompat`, for `p : U ⟶ B` étale and surjective with `B` locally
noetherian and `D : Datum p A.toGrp` preserving `lam`
(`PolarizedEtaleDescentCompatible P D W lam`), is the solution `Datum.ampleSolution` of
`D` given by the equivariant diagonal Poincaré bundle `equivariantBundle D hcompat` and
`bundle_isBaseChangeAmple`. It consists of a group scheme over `B`, an isomorphism of its
base change along `p` with the group scheme of `A`, and compatibility of this isomorphism
with the canonical and given descent data.
