# Orbital integrals over the cells of a parabolic

This module expands an integral over the orbit quotient `T_z \ G(F)` along the cells
`Q(F) K_c n_c` of a rational parabolic `Q = L U` of a facet realization `Y`. Each cell
becomes an integral over `T_z \ L(F)`, the radical `U(F)` and a compact open subgroup.
This is the change of variables at formula (3) in the proof of Lemme 5.1 of Waldspurger,
*Endoscopie et changement de caractéristique : intégrales orbitales pondérées* (2009),
§5.3, p. 1788. There the constant of the change of variables is
`c₁ = mes(L'_{v'})⁻¹ mes(U' ∩ L_{v'})⁻¹`.

## Definitions

Fix a parabolic `J : Y.Parabolic T q` and a point `z` of the Lie algebra of the original
Levi `M`. Write `H` for the stabilizer of its image in `G(F)` and `A = J.centralizer z`
for its stabilizer in `L(F)`.

- `orbitPoint J z g : LeftQuotient A → LeftQuotient H` sends the class of `l` to the
  class of `l g`, with `l` mapped into `G(F)` by `J.l`. It is well defined because `J.l`
  maps `A` into `H` (`mem_centralizer_iff`).
- `cellRegion J z D' n` is the image in `H \ G(F)` of the cell `Q(F) K' n`, where `K'` is
  the compact `D'.compact.K` of a position `D'`.
- `cellMass J D' du` is `mes(L(F) ∩ K') · mes(U(F) ∩ K')`, an extended nonnegative real.
  The Levi measure is `RationalLie.groupHaar J.model` and the radical measure is `du`.

## Results

- `cellMass_toReal`: for a representative `r` of a cell motion (`Representative`,
  module `FacetDoubleCosets`) with moved compact `r.moved`, the real value of
  `cellMass J r.moved du` is `J.leviMass U r.n * J.radicalMass U r.n du`. The two sets
  agree because `K'` is the conjugate `n K n⁻¹` of the original compact
  (`At.mem_conjugate` with the carrying property `r.graded.carries`).
- `mem_cellRegion`: assume the stabilizer of `z` in `G(F)` lies in `M(F)`. Then the class
  of `g` lies in `cellRegion J z r.moved r.n` if and only if `g ∈ J.cell U r.n`. Indeed
  `H ⊆ M(F) ⊆ L(F)` and cells are stable under left translation by `L(F)`.
- `measurePreserving_cell`: assume moreover that the orbit measure `mL` of `T_z \ L(F)`
  has stabilizer measure `m.dt` transported by `J.centralizerEquiv z hz`, and that `K'`
  is compatible with the Levi projection (`J.Projects D'`). Then the region is open and
  `0 < cellMass < ∞`. The map `(a, u, g) ↦ orbitPoint J z (u g n) a` carries
  `cellMass⁻¹ • (mL.ν × du × dg|_{K'})` to the restriction of `m.ν` to the region, where
  `dg = RationalLie.groupHaar Y.base.model`.
  This is `parabolicCell` (module `ParabolicCellProof`) applied to the closed embeddings
  of `L(F)` and `U(F)` into `G(F)` (`isClosedEmbedding_rationalPointMap`, with
  `J.restricts.closed`, `J.radical.isClosedSubgroup` and
  `J.Q.parabolic.isClosedSubgroup`). The commutation `u l = l u'` comes from
  `levi_mul_unipotent` (module `FacetFaceRadical`), and the closed stabilizers from
  `RationalLie.stabilizerStatement`. Both quotient measures are compatible by the
  fields `compatible` of the orbit measures. The map of `parabolicCell` sends
  `(a, u, g)` to the class of `l u g n` for `a` the class of `l`, which is `orbitPoint`.
- `integrable_cell`: if `f` is integrable for `m.ν`, its pullback by the map of
  `measurePreserving_cell` is integrable for `mL.ν × du × dg|_{K'}`. The factor
  `cellMass⁻¹` is finite and nonzero.
- `integral_eq_sum_cells`: let the cells `J.cell U (r c).n` of a finite family of
  representatives partition `G(F)`, each moved compact being compatible with the Levi
  projection (`J.Cells i r`). Then for `f` integrable for `m.ν`,

  `∫ f ∂m.ν = ∑_c (leviMass_c · radicalMass_c)⁻¹ • ∫ f(orbitPoint J z (u g n_c) a) ∂(mL.ν × du × dg|_{K_c})`

  with `K_c = (r c).moved.compact.K`. By `mem_cellRegion` the regions of the cells are
  disjoint and cover `H \ G(F)`. They are open, hence measurable, so the integral is the
  sum of the integrals over the regions (`integral_iUnion_fintype`). Each of these is
  rewritten by `measurePreserving_cell`, `integral_map`, `integral_smul_measure` and
  `cellMass_toReal`.

The result is stated with the integral over the product measure, not as an iterated
integral.
