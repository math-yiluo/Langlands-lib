# Corrected pullbacks composed with actual morphisms

Let \(R\) be a commutative ring and \(I\subset R\) an ideal with \(I^2=0\). For
smooth separated schemes over \(R\) with finite affine covers,
`reductionPullbackH1` is the corrected degree-one pullback along a morphism
\(m\colon X_0\to Y\) defined on the reduction \(X_0=X\times_R R/I\), given a
chart assignment compatible with \(m\). `schemePullbackH1` is the ordinary
pullback along an actual morphism. This module proves that the corrected
pullback is compatible with composition by actual morphisms on either side.
Morphisms are composed from right to left.

- `reductionMap`: the reduction \(X_0\to Y_0\) of a morphism \(X\to Y\) over
  \(R\), as the induced map of fibre products. `reductionMap_snd` and
  `reductionMap_fst` record that it lies over \(R/I\) and reduces the given
  morphism.

- `reducedSchemePullbackH1_eq_schemePullbackH1`: for an actual morphism
  \(\varphi\colon X\to Y\) over \(R\) and a morphism \(n\colon X_0\to Y_0\) of
  reductions over \(R/I\) reducing \(\varphi\), the corrected pullback
  `reducedSchemePullbackH1` along \(n\) is the ordinary pullback along
  \(\varphi\) (`reductionPullbackH1_eq_schemePullbackH1`).
- `reducedSchemePullbackH1_congr`: the corrected pullback depends only on the
  morphism of reductions, not on the proofs of its compatibilities.
- `schemePullbackH1_comp`: ordinary degree-one pullbacks compose with the
  composite chart assignment. The composite local pullback system of the two
  morphisms has the same section maps as the system of the composite
  (`Scheme.Hom.appLE_comp_appLE`). `schemePullbackH1_congr`: the ordinary
  pullback depends only on the morphism and the chart assignment.

- `reductionPullbackH1_comp_actual`: for an actual morphism
  \(\psi\colon Y\to Z\) over \(R\) with chart assignment \(\delta\), the
  corrected pullback along \(\psi\circ m\) (first \(m\), then \(\psi\)) with
  the composite chart assignment equals the ordinary pullback along \(\psi\)
  followed by the corrected pullback along \(m\).
- `actual_comp_reductionPullbackH1`: for an actual morphism
  \(\psi\colon X'\to X\) over \(R\) with chart assignment \(\alpha\), and a
  morphism \(n\colon X'_0\to X_0\) of reductions with
  \(r_X\circ n=\psi\circ r_{X'}\) (where \(r\) denotes the projections from the
  reductions), the corrected pullback along \(m\circ n\)
  equals the corrected pullback along \(m\) followed by the ordinary pullback
  along \(\psi\).

## Proof

In both cases the composite local pullback system (`LocalPullbacks.comp`) of
the system chosen for \(m\) (`localPullbacksOfReduction`) and the system of
the actual morphism (`LocalPullbacks.ofMorphism`) is compared with the system
chosen for the composite morphism. On each tuple intersection, the two
section maps agree after reduction modulo \(I\): reduction of the chosen
local lifts gives the section maps of the reduced morphisms
(`localPullbacksOfReduction_reduce_sections`), and the section maps of a
composite are the composites of the section maps
(`Scheme.Hom.appLE_comp_appLE`). Since the kernel of reduction on the
sections of an affine open is the extended ideal
(`quotientReductionMap_appLE`), the two systems are congruent, so
`LocalPullbacks.pullbackH1_eq_of_congruent` identifies their degree-one maps.
Composition of the systems corresponds to composition of the maps
(`LocalPullbacks.pullbackH1_comp`), and the system of an actual morphism
gives its ordinary pullback (`ofMorphism_pullbackH1_eq_schemePullbackH1`).
