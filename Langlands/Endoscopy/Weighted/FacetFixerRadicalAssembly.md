# The one-chart radical statement from its Jacobian identity

Module `Langlands.Endoscopy.Weighted.FacetFixerRadicalAssembly`.

`Facet.FixerRadicalStatement` (module `FacetFixerRadical`) has three parts, stated for a
chart realizing a transport at a position `v`, a cocharacter `ν` in the apartment, the
centralizer representative `l : L ⟶ C.G` and the unipotent representative `u : U ⟶ C.G`.

1. The Haar measure `du` gives positive real mass to the set of `b` with `u(b)` fixing `v`.
2. Suppose that mass is one and the additive Haar measure `dN` on the Lie
   radical gives its depth-zero lattice mass one. For `z` with `C.RegularIn R (dl z)` and a rational point
   `m` of `L`, put `Z = dl(Ad(m⁻¹) z)`, where `dl` denotes the differential of `l`.
   The displacement `b ↦ Ad(u(b)⁻¹) Z − Z` is continuous and maps `U(F)`
   bijectively onto `C.radicalLie ν`.
3. Under the same hypotheses the Jacobian identity holds as stated in
   `Facet.FixerJacobianStatement` (module `FacetFixerJacobian`).

These are ingredients of the change of variables in J.-L. Waldspurger,
*Endoscopie et changement de caractéristique. Intégrales orbitales pondérées*
(2009), §5.3, from (7) to (8), pp. 1790–1791.

## Results

- `fixerRadical_of_fixerJacobian : FixerJacobianStatement → FixerRadicalStatement`.
- `radicalMeasure_of_fixerJacobian` deduces `RadicalMeasureStatement` (module
  `FacetRadicalTest`) from `FixerJacobianStatement` in the universes `u` and `u'`
  of the two charts.

## Proof

- Part 1 is `measureReal_fixer_unipotent_pos` (module `FacetFixerRadicalMass`).
- Part 2 is `RationalDisplacement.continuous_bijOn_displacement_of_isRepresentedBy`
  (module `UnipotentRationalDisplacement`) at the Lie vector `Ad(m⁻¹) z` of `L`. Its
  hypothesis, that `ad Z` is injective on the Lie algebra of `U_G(ν)`, is
  `Chart.radical_injective_of_regularIn` (module `FacetRegularRadical`).
- Part 3 is the hypothesis `FixerJacobianStatement`, applied to the same data.

`radicalMeasure_of_fixerJacobian` composes this with `radicalMeasure_of_fixerRadical`
(module `FacetRadicalTestReduction`).
